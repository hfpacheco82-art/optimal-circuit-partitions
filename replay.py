from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import collections, hashlib, json, subprocess, sys, re
p=Path(__file__).resolve().parent
g=json.loads((p/'graph.json').read_text())
workers=int(sys.argv[1]) if len(sys.argv)>1 else 3
(p/'objects').mkdir(exist_ok=True)
(p/'logs').mkdir(exist_ok=True)
digests={}
for m in g:
    f=p/'sources'/f'{m}.lean'
    b=f.read_text()
    t=re.sub(r'/\-.*?\-/', '',b,flags=re.S)
    t=re.sub(r'--[^\n]*|"([^"\\]|\\.)*"',"",t)
    if re.search(r'(?m)\b(?:native_decide|sorryAx|sorry|admit)\b|^\s*(?:private\s+)?axiom\s',t):
        raise SystemExit(f'Unexpected oracle/placeholder in {m}')
    digests[m]=hashlib.sha256(f.read_bytes()).hexdigest()
def build(m):
    f=p/'sources'/f'{m}.lean'
    out=p/'objects'/f'{m}.olean'
    log=p/'logs'/f'{m}.log'
    with log.open('wb') as fp:
        fp.write((m+' '+digests[m]+'\n').encode());fp.flush()
        rc=subprocess.call(['lean','-j','1','--root='+str(p/'sources'),'-o',str(out),str(f)],stdout=fp,stderr=subprocess.STDOUT)
        fp.write(f'EXIT={rc}\n'.encode())
    if rc!=0: out.unlink(missing_ok=True)
    return m,rc
# Stamps key local source bytes and local import digests; use a clean objects directory after any toolchain or library change.
# Replaying with an empty objects directory never trusts historical project objects.
def key(m):
    return hashlib.sha256((digests[m]+''.join(keys[d] for d in g[m])).encode()).hexdigest()
indeg={m:len(set(ds)) for m,ds in g.items()}
rev=collections.defaultdict(list)
for m,ds in g.items():
    for d in set(ds):rev[d].append(m)
def closure(*roots):
    keep=set()
    todo=list(roots)
    while todo:
        m=todo.pop()
        if m not in g or m in keep:continue
        keep.add(m)
        todo.extend(g[m])
    return keep
fast=closure('TIR3CP14TraversalBudget','TIR3MomentStirling','TIR3MomentBoundedProtocol')
article=closure('TIR3CP14Affine','TIR3Section103')
def prio(m):
    return (0 if m in fast else 1 if m in article else
            3 if m.startswith('CP07V99Check') else 2, m)
avail=list(m for m in g if indeg[m]==0)
keys={}
done=set()
def success(m):
    done.add(m)
    for j in rev[m]:
        indeg[j]-=1
        if indeg[j]==0:avail.append(j)
with ThreadPoolExecutor(max_workers=workers) as ex:
    pending={}
    while avail or pending:
        while avail and len(pending)<workers:
            max_heavy=max(1,workers//3)
            heavy_running=sum(m.startswith('CP07V99Check') for m in pending.values())
            candidates=[m for m in avail if heavy_running<max_heavy or not m.startswith('CP07V99Check')]
            if not candidates: break
            m=min(candidates,key=prio)
            avail.remove(m)
            keys[m]=key(m)
            stamp=p/'objects'/f'{m}.stamp'
            log=p/'logs'/f'{m}.log'
            if (p/'objects'/f'{m}.olean').is_file() and stamp.is_file() and stamp.read_text()==keys[m] and log.is_file() and log.read_bytes().endswith(b'EXIT=0\n'):
                success(m);continue
            stamp.unlink(missing_ok=True)
            pending[ex.submit(build,m)]=m
        if not pending:continue
        fs,_=wait(pending,return_when=FIRST_COMPLETED)
        for f in fs:
            m,rc=f.result();pending.pop(f)
            print(f'{m}: EXIT={rc} | {len(done)+1}/{len(g)}',flush=True)
            if rc: raise SystemExit(f'FAILED {m}')
            (p/'objects'/f'{m}.stamp').write_text(keys[m])
            success(m)
if len(done)!=len(g):raise SystemExit('Unresolved cyclic dependency')
# Build and audit the entire local graph in a single fresh Lean process.
audit=p/'AuditUnion.lean'
audit.write_text('import Lean\n'+''.join('import '+m+'\n' for m in g)+'''
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := ['''+','.join('`'+m for m in g)+''']
  let selected := mods.filterMap fun m => (env.getModuleIdx? m).map fun idx => (idx,m)
  unless selected.length == mods.length do throwError "missing local module"
  let owners := selected.foldl (fun (map : Std.HashMap Nat Name) (i,m) => map.insert i.toNat m) {}
  let owned := env.constants.fold (fun acc n c =>
    match env.getModuleIdxFor? n, c with
    | some i, .thmInfo _ => match owners[i.toNat]? with
      | some m => acc.push (m,n)
      | none => acc
    | _, _ => acc) (#[] : Array (Name × Name))
  let (_, audit) := ((owned.forM fun (entry : Name × Name) => Lean.CollectAxioms.collect entry.2).run env).run {}
  for ax in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unauthorized transitive axiom {ax}"
  for (m,n) in owned.qsort (fun x y => if x.1 == y.1 then x.2.toString < y.2.toString else x.1.toString < y.1.toString) do
    logInfo m!"AUDIT {m} {n}"
  logInfo m!"AXIOM_UNION={audit.axioms.toList}"
  logInfo m!"AUDIT_COUNT={owned.size}"
''')
with (p/'logs'/'AuditUnion.log').open('wb') as fp:
    rc=subprocess.call(['lean','-j','1',str(audit)],stdout=fp,stderr=subprocess.STDOUT)
    fp.write(f'EXIT={rc}\n'.encode())
if rc:raise SystemExit('Transitive audit failed')
print(f'Clean source graph checked: {len(done)} modules; transitive audit EXIT=0',flush=True)
