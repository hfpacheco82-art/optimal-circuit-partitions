import Mathlib.Data.List.NatAntidiagonal
import Mathlib.Tactic

/-! Finite models for the compressed port configurations.
-/
namespace TIR2.CP07.V99

abbrev Group := Nat × Nat × Nat

def Group.ports (g : Group) : List Nat :=
  List.replicate g.1 0 ++ List.replicate g.2.1 1 ++ List.replicate g.2.2 2

def Group.fits (g rem : Group) : Bool :=
  g.1 ≤ rem.1 && g.2.1 ≤ rem.2.1 && g.2.2 ≤ rem.2.2

def Group.sub (rem g : Group) : Group :=
  (rem.1-g.1, rem.2.1-g.2.1, rem.2.2-g.2.2)

def Group.total (g : Group) : Nat := g.1 + g.2.1 + g.2.2

def groups : List Group :=
  ((List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 4).map fun c => (a,b,c)).filter fun g =>
      (if g.1 > 0 then 1 else 0) + (if g.2.1 > 0 then 1 else 0) +
        (if g.2.2 > 0 then 1 else 0) ≥ 2

/-- Nondecreasing multiplicity triples, using at most the available number of ports as fuel. -/
def outside : Nat → Group → List Group → List (List Group)
  | 0, rem, _ => if rem = (0,0,0) then [[]] else []
  | n+1, rem, gs =>
    if rem = (0,0,0) then [[]] else
      (List.range gs.length).flatMap fun i =>
        match gs[i]? with
        | none => []
        | some g =>
          if g.fits rem then (outside n (rem.sub g) (gs.drop i)).map (g :: ·)
          else []

abbrev Edge := Nat × Nat

def possibleEdges (k : Nat) : List Edge :=
  (List.range k).flatMap fun i => ((List.range i).map fun j => (j,i))

def selectBits {α} (m : Nat) (xs : List α) : List α :=
  (xs.zipIdx.filter fun v => m.testBit v.2).map Prod.fst

def inner (k m : Nat) : List Edge := selectBits m (possibleEdges k)

def incident (v : Nat) (e : Edge) : Bool := e.1 == v || e.2 == v

def vacant (k : Nat) (es : List Edge) : Group :=
  let d v := if v < k then 3 - (es.filter (incident v)).length else 0
  (d 0, d 1, d 2)

def boundary (k : Nat) (gs : List Group) : List Edge :=
  gs.zipIdx.flatMap fun (g,i) => g.ports.map fun v => (v,k+i)

def closeStep (es : List Edge) (del : Nat) (a : Nat) : Nat :=
  es.foldl (fun b e =>
    if e.1 == del || e.2 == del then b else
    if a.testBit e.1 || a.testBit e.2 then b ||| (1 <<< e.1) ||| (1 <<< e.2) else b) a

def connected (n : Nat) (es : List Edge) (del : Nat) : Bool :=
  let st := if del == 0 then 1 else 0
  let final := (List.range n).foldl (fun a _ => closeStep es del a) (1 <<< st)
  final == ((1 <<< n)-1) ^^^ (if del < n then 1 <<< del else 0)

def accepts (k : Nat) (es : List Edge) (gs : List Group) : Bool :=
  let n := k+gs.length
  connected n (es ++ boundary k gs) n &&
    (List.range k).all (connected n (es ++ boundary k gs))

def models (k : Nat) : List (List Edge × List Group) :=
  (List.range (2^(possibleEdges k).length)).flatMap fun m =>
    let es := inner k m
    ((outside (3*k) (vacant k es) groups).filter (accepts k es)).map (es, ·)

def indices (es : List Edge) (v : Nat) : List Nat :=
  ((es.zipIdx.filter fun (e,_) => incident v e).map Prod.snd)

def bits (es : List Nat) : Nat := es.foldl (fun a b => a ||| (1 <<< b)) 0

def localLift (b0 b1 b2 : Bool) : Nat :=
  let s := xor b0 (xor b1 b2)
  (if xor b1 s then 1 else 0) + (if xor b0 s then 2 else 0) + (if s then 8 else 0)

def kernelMasks (k : Nat) (es : List Edge) (gs : List Group) : List Nat :=
  let allE := es ++ boundary k gs
  let e := es.length
  let localIdx := (List.range k).map (indices allE)
  let outerBits := (List.range gs.length).map fun j => bits (indices allE (k+j))
  let tr := (List.range k).map fun i => 7 <<< (4*i)
  (List.range (2^(e+gs.length))).flatMap fun x =>
    let outs := x >>> e
    let flags := (selectBits outs outerBits).foldl (· ||| ·) (x % 2^e)
    let base := localIdx.zipIdx.foldl (fun a (l,i) =>
       a ||| ((localLift (flags.testBit l[0]!) (flags.testBit l[1]!) (flags.testBit l[2]!)) <<< (4*i)))
       (outs <<< (4*k))
    (List.range (2^k)).filterMap fun t =>
      let y := (selectBits t tr).foldl (· ^^^ ·) base
      if y = 0 then none else some y

def submask (a b : Nat) : Bool := a &&& b == a

def minimalMasks (xs : List Nat) : List Nat :=
  xs.filter fun x => !(xs.any fun y => y != x && submask y x)

def avoidTrios (k : Nat) (xs : List Nat) : List Nat :=
  xs.filter fun x => (List.range k).all fun i => x != (7 <<< (4*i))

/-- Exact covers as ordered search paths. -/
def cover : Nat → Nat → List Nat → Bool
  | 0, rem, _ => rem == 0
  | n+1, rem, xs =>
    if rem = 0 then false else
      xs.any fun a => submask a rem && cover n (rem ^^^ a) xs

def hasCover (k : Nat) (m : List Edge × List Group) : Bool :=
  cover (k+1) ((1 <<< (4*k+m.2.length))-1)
    (avoidTrios k (minimalMasks (kernelMasks k m.1 m.2)))

end TIR2.CP07.V99
