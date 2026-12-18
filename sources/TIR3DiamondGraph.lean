import TIR3AffineArticle

open scoped Classical BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70
namespace TIR3.DiamondGraph
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (e : E) (u v : V)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

abbrev VX (V : Type*) := V ⊕ Fin 4
abbrev EX (e : E) := {f : E // f ≠ e} ⊕ Fin 7

def tips (k : Fin 7) : Fin 4 × Fin 4 :=
  ![(0,0),(1,1),(0,2),(0,3),(1,2),(1,3),(2,3)] k

def edge (k : Fin 7) : Finset (VX V) :=
  if k = 0 then {Sum.inl u, Sum.inr 0}
  else if k = 1 then {Sum.inl v, Sum.inr 1}
  else {Sum.inr (tips k).1, Sum.inr (tips k).2}

def ends : EX e → Finset (VX V)
  | .inl f => (G.ends f.val).map Function.Embedding.inl
  | .inr k => edge u v k

theorem tips_ne (k : Fin 7) (h0 : k ≠ 0) (h1 : k ≠ 1) : (tips k).1 ≠ (tips k).2 := by
  revert k
  decide

theorem edge_card (k : Fin 7) : (edge u v k).card = 2 := by
  by_cases h0 : k = 0
  · simp [edge,h0]
  · by_cases h1 : k = 1
    · simp [edge,h0,h1]
    · simp [edge,h0,h1,tips_ne k h0 h1]

theorem edge_new (k : Fin 7) : Sum.inr (tips k).2 ∈ edge u v k := by
  fin_cases k <;> simp [edge,tips]

def newEnds (k : Fin 7) : Finset (Fin 4) :=
  if k = 0 then {0} else if k = 1 then {1} else {(tips k).1,(tips k).2}

theorem newEnds_inj : Function.Injective newEnds := by decide

theorem mem_new (k : Fin 7) (i : Fin 4) :
    Sum.inr i ∈ edge u v k ↔ i ∈ newEnds k := by
  by_cases h0 : k = 0
  · simp [edge,newEnds,h0]
  · by_cases h1 : k = 1 <;> simp [edge,newEnds,h0,h1]

theorem mem_old (x : V) (k : Fin 7) :
    Sum.inl x ∈ edge u v k ↔ (k = 0 ∧ x = u) ∨ (k = 1 ∧ x = v) := by
  by_cases h0 : k = 0
  · simp [edge,h0]
  · by_cases h1 : k = 1 <;> simp [edge,h0,h1]

theorem ends_injective : Function.Injective (ends G e u v) := by
  rintro (f|i) (g|j) h
  · congr 1
    apply Subtype.ext
    apply G.simple
    exact Finset.map_injective Function.Embedding.inl h
  · have H := edge_new u v j
    change (G.ends f.val).map Function.Embedding.inl = edge u v j at h
    rw [← h] at H
    simpa using H
  · have H := edge_new u v i
    change edge u v i = (G.ends g.val).map Function.Embedding.inl at h
    rw [h] at H
    simpa using H
  · congr 1
    apply newEnds_inj
    ext x
    rw [← mem_new u v,← mem_new u v]
    exact iff_of_eq (congrArg (fun S : Finset (VX V) => Sum.inr x ∈ S) h)

def newPorts (i : Fin 4) : Fin 3 ↪ Fin 7 :=
  let f (i : Fin 4) (j : Fin 3) : Fin 7 := ![![0,2,3],![1,4,5],![2,4,6],![3,5,6]] i j
  ⟨f i, (by decide : ∀ i, Function.Injective (f i)) i⟩

theorem newPorts_mem (i : Fin 4) (k : Fin 7) :
    i ∈ newEnds k ↔ ∃ j, newPorts i j = k := by revert i k; decide

noncomputable def oldEdge (f : E) (x : V) : EX e :=
  if h : f = e then .inr (if x = u then 0 else 1) else .inl ⟨f,h⟩

theorem oldEdge_injective (x : V) : Function.Injective (fun f => oldEdge e u f x) := by
  intro f g h
  by_cases a : f = e <;> by_cases b : g = e <;> simp_all [oldEdge]

variable {G} (L : Labelling G)

theorem old_port_mem (x : V) (j : Fin 3) : x ∈ G.ends (L.port x j) := by
  rw [← mem_ports,← L.onboard]
  exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩

noncomputable def chart (x : VX V) : Fin 3 ↪ EX e :=
  match x with
  | .inl w => (L.port w).trans ⟨fun f => oldEdge e u f w,oldEdge_injective e u w⟩
  | .inr i => (newPorts i).trans Function.Embedding.inr

theorem chart_exact (uv : u ≠ v) (he : G.ends e = {u,v})
    (x : VX V) (f : EX e) : x ∈ ends G e u v f ↔ ∃ j, chart e u L x j = f := by
  cases x with
  | inr i =>
    cases f with
    | inl f =>
      change Sum.inr i ∈ (G.ends f.val).map Function.Embedding.inl ↔ _
      simp [chart]
    | inr k =>
      change Sum.inr i ∈ edge u v k ↔ _
      rw [mem_new,newPorts_mem]
      simp [chart]
  | inl x =>
    have port_iff (f : E) : x ∈ G.ends f ↔ ∃ j, L.port x j = f := by
      rw [← mem_ports,← L.onboard]
      simp
    cases f with
    | inl f =>
      change Sum.inl x ∈ (G.ends f.val).map Function.Embedding.inl ↔ _
      have H : Sum.inl x ∈ (G.ends f.val).map (Function.Embedding.inl : V ↪ VX V) ↔ x ∈ G.ends f.val := by
        simp
      rw [H,port_iff]
      change (∃ j, L.port x j = f.val) ↔ ∃ j, oldEdge e u (L.port x j) x = Sum.inl f
      constructor
      · rintro ⟨j,h⟩
        exact ⟨j,by simp [oldEdge,h,f.property]⟩
      · rintro ⟨j,h⟩
        by_cases q : L.port x j = e
        · simp [oldEdge,q] at h
        · simp only [oldEdge,dif_neg q,Sum.inl.injEq] at h
          exact ⟨j,congrArg Subtype.val h⟩
    | inr k =>
      change Sum.inl x ∈ edge u v k ↔ _
      rw [mem_old]
      constructor
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · obtain ⟨j,h⟩ := (port_iff e).mp (by simp [he])
          exact ⟨j,by simp [chart,oldEdge,h]⟩
        · obtain ⟨j,h⟩ := (port_iff e).mp (by simp [he])
          exact ⟨j,by simp [chart,oldEdge,h,uv.symm]⟩
      · rintro ⟨j,h⟩
        have hh : oldEdge e u (L.port x j) x = Sum.inr k := h
        by_cases q : L.port x j = e
        · have m := old_port_mem L x j
          rw [q,he] at m
          rcases (show x = u ∨ x = v by simpa using m) with rfl|rfl
          · left; exact ⟨by simpa [oldEdge,q] using hh.symm,rfl⟩
          · right; exact ⟨by simpa [oldEdge,q,uv.symm] using hh.symm,rfl⟩
        · simp [oldEdge,q] at hh

noncomputable def expand (uv : u ≠ v) (he : G.ends e = {u,v}) : Network (VX V) (EX e) where
  ends := ends G e u v
  loopless := by rintro (f|k); exact (Finset.card_map _).trans (G.loopless _); exact edge_card u v k
  simple := ends_injective G e u v
  cubic x := by
    have H : Finset.univ.filter (fun f : EX e => x ∈ ends G e u v f) = Finset.univ.map (chart e u L x) := by
      ext f
      simp [chart_exact e u v L uv he]
    rw [H,Finset.card_map,Finset.card_univ]
    rfl

noncomputable def expandLabels (uv : u ≠ v) (he : G.ends e = {u,v}) : Labelling (expand e u v L uv he) where
  port := chart e u L
  onboard x := by ext; simp [ports,expand,chart_exact e u v L uv he]

end TIR3.DiamondGraph

#print axioms TIR3.DiamondGraph.expand
#print axioms TIR3.DiamondGraph.expandLabels
