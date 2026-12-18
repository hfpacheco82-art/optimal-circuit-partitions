import TIR3DiamondGraph

open scoped Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open M06.Bridge TIR3.DiamondGraph TIR2.V87.AM13 TIR2.CP07.V99.AM11
namespace TIR3.DiamondConnected
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {e : E} {u v : V} (L : Labelling G)
variable (uv : u ≠ v) (he : G.ends e = {u,v})
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

noncomputable abbrev graph := expand e u v L uv he
abbrev Reach (d : VX V) := Relation.ReflTransGen (Link (Adjacent (graph L uv he)) (· ≠ d))

theorem retained {x y : V} (d : VX V) (hx : Sum.inl x ≠ d) (hy : Sum.inl y ≠ d)
    (h : x ≠ y) (f : {f // f ≠ e}) (hf : G.ends f.val = {x,y}) :
    Reach L uv he d (.inl x) (.inl y) := by
  apply Relation.ReflTransGen.single
  refine ⟨hx,hy,(fun H => h (Sum.inl.inj H)),Sum.inl f,?_⟩
  change (G.ends f.val).map Function.Embedding.inl = _
  simp [hf]

def nodes (i : Fin 6) (u v : V) : VX V :=
  if h : i.val < 4 then .inr ⟨i.val,h⟩ else if i = 4 then .inl u else .inl v

@[simp] theorem node4 : nodes (4 : Fin 6) u v = Sum.inl u := by
  rw [nodes,dif_neg (by decide),if_pos rfl]
@[simp] theorem node5 : nodes (5 : Fin 6) u v = Sum.inl v := by
  rw [nodes,dif_neg (by decide),if_neg (by decide)]

def localPairs (k : Fin 7) : Fin 6 × Fin 6 := ![(4,0),(5,1),(0,2),(0,3),(1,2),(1,3),(2,3)] k

include uv in
theorem nodes_inj : Function.Injective (fun i => nodes i u v) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [nodes,uv,uv.symm] at *

theorem localEnds (k : Fin 7) :
    ends G e u v (.inr k) = {nodes (localPairs k).1 u v,nodes (localPairs k).2 u v} := by
  fin_cases k <;> simp [ends,edge,localPairs,tips] <;> rfl

def LA (i j : Fin 6) : Prop :=
  ∃ k : Fin 7, (localPairs k = (i,j)) ∨ (localPairs k = (j,i))

instance (i j : Fin 6) : Decidable (LA i j) := by unfold LA; infer_instance

theorem ladj (i j : Fin 6) (h : LA i j) :
    Adjacent (graph L uv he) (nodes i u v) (nodes j u v) := by
  have ne : ∀ k, (localPairs k).1 ≠ (localPairs k).2 := by decide
  rcases h with ⟨k,h|h⟩
  · refine ⟨fun eq => ne k (by rw [h]; exact nodes_inj uv eq),.inr k,?_⟩
    change ends G e u v (.inr k) = _
    rw [localEnds,h]
  · refine ⟨fun eq => ne k (by rw [h]; exact (nodes_inj uv eq).symm),.inr k,?_⟩
    change ends G e u v (.inr k) = _
    rw [localEnds,h,Finset.pair_comm]

theorem local_step (d : VX V) (i j : Fin 6) (hi : nodes i u v ≠ d) (hj : nodes j u v ≠ d)
    (h : i = j ∨ LA i j) : Reach L uv he d (nodes i u v) (nodes j u v) := by
  rcases h with rfl|h
  · exact .refl
  · exact .single ⟨hi,hj,ladj L uv he i j h⟩

def pad (r : Fin 7) (x : Fin 4) : Fin 6 × Fin 6 × Fin 6 :=
  ![ ![(0,0,4),(1,1,5),(1,1,5),(1,1,5)],
     ![(0,0,4),(1,1,5),(0,0,4),(0,0,4)],
     ![(0,0,4),(1,1,5),(0,0,4),(0,0,4)],
     ![(0,0,4),(1,1,5),(0,0,4),(0,0,4)],
     ![(2,1,5),(1,1,5),(1,1,5),(1,1,5)],
     ![(0,0,4),(2,0,4),(0,0,4),(0,0,4)],
     ![(0,0,4),(1,1,5),(0,0,4),(0,0,4)] ] r x

theorem pad_valid : ∀ (r : Fin 7) (x : Fin 4), x.val ≠ r.val →
    let y : Fin 6 := ⟨x.val,by omega⟩
    let p := pad r x
    p.1.val ≠ r.val ∧ p.2.1.val ≠ r.val ∧ p.2.2.val ≠ r.val ∧
    (p.2.2 = 4 ∨ p.2.2 = 5) ∧
    (y = p.1 ∨ LA y p.1) ∧ (p.1 = p.2.1 ∨ LA p.1 p.2.1) ∧
    (p.2.1 = p.2.2 ∨ LA p.2.1 p.2.2) := by decide

theorem attach_new (d : VX V) (x : Fin 4) (hx : Sum.inr x ≠ d) :
    ∃ t : V, (t = u ∨ t = v) ∧ Sum.inl t ≠ d ∧ Reach L uv he d (.inr x) (.inl t) := by
  classical
  let r : Fin 7 := if h : ∃ i : Fin 6, nodes i u v = d then
    ⟨h.choose.val, by have := h.choose.isLt; omega⟩ else 6
  have safe (k : Fin 6) : k.val ≠ r.val → nodes k u v ≠ d := by
    intro hk eq
    have H : ∃ i : Fin 6, nodes i u v = d := ⟨k,eq⟩
    have I : k = H.choose := nodes_inj uv (eq.trans H.choose_spec.symm)
    exact hk (by simp [r,H,I])
  let j : Fin 6 := ⟨x.val,by omega⟩
  have jx : nodes j u v = Sum.inr x := by simp [j,nodes,x.isLt]
  have valid : x.val ≠ r.val := by
    intro H
    by_cases hd : ∃ i : Fin 6, nodes i u v = d
    · have E : j = hd.choose := Fin.ext (by simpa [r,hd,j] using H)
      exact hx (jx.symm.trans (E ▸ hd.choose_spec))
    · have := x.isLt
      simp [r,hd] at H
      omega
  obtain ⟨h₁,h₂,h₃,hp,s₁,s₂,s₃⟩ := pad_valid r x valid
  let p := pad r x
  have A := local_step L uv he d j p.1 (by rwa [jx]) (safe _ h₁) s₁
  have B := local_step L uv he d p.1 p.2.1 (safe _ h₁) (safe _ h₂) s₂
  have C := local_step L uv he d p.2.1 p.2.2 (safe _ h₂) (safe _ h₃) s₃
  have H := A.trans (B.trans C)
  rcases hp with hu|hv
  · have ep : nodes p.2.2 u v = Sum.inl u := by rw [hu,node4]
    refine ⟨u,.inl rfl,?_,?_⟩
    · exact ep ▸ safe _ h₃
    · rwa [jx,ep] at H
  · have ep : nodes p.2.2 u v = Sum.inl v := by rw [hv,node5]
    refine ⟨v,.inr rfl,?_,?_⟩
    · exact ep ▸ safe _ h₃
    · rwa [jx,ep] at H

def kept (x y : V) : Prop := x ≠ y ∧ ∃ f : {f // f ≠ e}, G.ends f.val = {x,y}
theorem kept_symm : Symmetric (kept (G := G) (e := e)) :=
  fun _ _ h => ⟨h.1.symm,h.2.imp fun _ hp => by rwa [Finset.pair_comm]⟩

include L he in
theorem kept_connected (bc : Biconn (Adjacent G)) :
    ∀ x y, Relation.ReflTransGen (kept (G := G) (e := e)) x y := by
  obtain ⟨i,hi⟩ := port_onto L u e ((mem_ports G u e).mpr (by simp [he]))
  have j_ne : ∃ j : Fin 3, j ≠ i := (by decide : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i) i
  obtain ⟨j,hj⟩ := j_ne
  let w := TIR3.PhysicalPortGraph.other L u j
  have wu : w ≠ u := (TIR3.PhysicalPortGraph.other_spec L u j).2
  have fe : L.port u j ≠ e := fun h => hj ((L.port u).injective (h.trans hi.symm))
  have edge : kept (G := G) (e := e) u w :=
    ⟨wu.symm,⟨L.port u j,fe⟩,TIR3.PhysicalPortGraph.port_ends_exact L u j⟩
  have fromU (x : V) : Relation.ReflTransGen (kept (G := G) (e := e)) u x := by
    by_cases g : x = u
    · subst x; exact .refl
    · have H := bc u w x wu g
      have P : Relation.ReflTransGen (kept (G := G) (e := e)) w x := by
        clear g
        induction H with
        | refl => exact .refl
        | @tail x y q l ih =>
          obtain ⟨hx,hy,n,k,hk⟩ := l
          exact ih.tail ⟨n,⟨k,fun h => by
            subst k
            have A : u ∈ ({x,y} : Finset V) := hk ▸ (by simp [he] : u ∈ G.ends e)
            exact (show u = x ∨ u = y by simpa using A).elim (fun a => hx a.symm) (fun a => hy a.symm)⟩,hk⟩
      exact (Relation.ReflTransGen.single edge).trans P
  intro x y
  exact (Relation.ReflTransGen.symmetric kept_symm (fromU x)).trans (fromU y)

theorem route_uv (w : V) (hu : u ≠ w) (hv : v ≠ w) :
    Reach L uv he (.inl w) (.inl u) (.inl v) := by
  have E (i : Fin 6) (h : i.val < 4) : nodes i u v ≠ Sum.inl w := by simp [nodes,h]
  have A := local_step L uv he (.inl w) 4 0 (by simpa only [node4,ne_eq,Sum.inl.injEq] using hu) (E 0 (by decide))
    (.inr ⟨0,.inl rfl⟩)
  have B := local_step L uv he (.inl w) 0 2 (E 0 (by decide)) (E 2 (by decide)) (.inr ⟨2,.inl rfl⟩)
  have C := local_step L uv he (.inl w) 2 1 (E 2 (by decide)) (E 1 (by decide)) (.inr ⟨4,.inr rfl⟩)
  have D := local_step L uv he (.inl w) 1 5 (E 1 (by decide)) (by simpa only [node5,ne_eq,Sum.inl.injEq] using hv) (.inr ⟨1,.inr rfl⟩)
  exact A.trans (B.trans (C.trans D))

theorem old_connect (bc : Biconn (Adjacent G)) (d : VX V) (x y : V)
    (hx : Sum.inl x ≠ d) (hy : Sum.inl y ≠ d) : Reach L uv he d (.inl x) (.inl y) := by
  cases d with
  | inr k =>
    have H := kept_connected L (e := e) he bc x y
    induction H with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨n,f,hf⟩ := h
      exact (ih (by simp)).trans (retained L uv he _ (by simp) (by simp) n f hf)
  | inl w =>
    have H := bc w x y (fun g => hx (congrArg Sum.inl g)) (fun g => hy (congrArg Sum.inl g))
    clear hy hx
    induction H with
    | refl => exact .refl
    | @tail a b h ab ih =>
      obtain ⟨aw,bw,n,f,hf⟩ := ab
      by_cases fe : f = e
      · have A : a = u ∨ a = v := by
          have h' : a ∈ G.ends e := by rw [← fe,hf]; simp
          simpa [he] using h'
        have B : b = u ∨ b = v := by
          have h' : b ∈ G.ends e := by rw [← fe,hf]; simp
          simpa [he] using h'
        rcases A with rfl|rfl <;> rcases B with rfl|rfl
        · exact (n rfl).elim
        · exact ih.trans (route_uv L uv he w aw bw)
        · exact ih.trans (TIR2.V88.Separators.reach_symm _ (fun _ _ => adjacent_symm _) (route_uv L uv he w bw aw))
        · exact (n rfl).elim
      · exact ih.trans (retained L uv he _ (by simpa using aw) (by simpa using bw) n ⟨f,fe⟩ hf)

theorem expanded_biconnected (bc : Biconn (Adjacent G)) :
    Biconn (Adjacent (graph L uv he)) := by
  intro d x y hx hy
  have attach (z : VX V) (hz : z ≠ d) :
      ∃ a : V, Sum.inl a ≠ d ∧ Reach L uv he d z (.inl a) := by
    cases z with
    | inl a => exact ⟨a,hz,.refl⟩
    | inr b =>
      obtain ⟨a,_,hA,H⟩ := attach_new L uv he d b hz
      exact ⟨a,hA,H⟩
  obtain ⟨a,ha,A⟩ := attach x hx
  obtain ⟨b,hb,B⟩ := attach y hy
  exact A.trans ((old_connect L uv he bc d a b ha hb).trans (TIR2.V88.Separators.reach_symm _ (fun _ _ => adjacent_symm _) B))

end TIR3.DiamondConnected

#print axioms TIR3.DiamondConnected.expanded_biconnected
