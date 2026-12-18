import M07V80OrderInsert
import Mathlib.Combinatorics.SimpleGraph.Path

open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

def outsideSimpleGraph (K : Finset V) : SimpleGraph {v : V // v ∉ K} where
  Adj a b := outsideAdj G K a b
  symm := fun _ _ h => adjacent_symm G h
  loopless := fun _ h => h.1 rfl

theorem reach_simple (K : Finset V) {a b : {v : V // v ∉ K}}
    (h : OutsideReach G K a b) : (outsideSimpleGraph G K).Reachable a b := by
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail h e ih => exact ih.trans (SimpleGraph.Adj.reachable (G := outsideSimpleGraph G K) e)

theorem reach_symm (K : Finset V) {a b : {v : V // v ∉ K}}
    (h : OutsideReach G K a b) : OutsideReach G K b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h e ih => exact (Relation.ReflTransGen.single (r := outsideAdj G K) (adjacent_symm G e)).trans ih

/-- A simple path indexed by consecutive naturals. -/
structure IndexedPath (n : ℕ) (point : ℕ → V) : Prop where
  inj : ∀ i ≤ n, ∀ j ≤ n, point i = point j → i = j
  adj : ∀ i < n, Adjacent G (point i) (point (i+1))

theorem indexed_outside_path (K : Finset V) {a b : {v : V // v ∉ K}}
    (h : OutsideReach G K a b) :
    ∃ n point, IndexedPath G n point ∧ point 0 = a.val ∧ point n = b.val ∧
      ∀ i, point i ∉ K := by
  obtain ⟨p,hp⟩ := (reach_simple G K h).exists_isPath
  refine ⟨p.length,fun i => (p.getVert i).val,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i hi j hj he
    have hi' : i < p.support.length := by rw [p.length_support]; omega
    have hj' : j < p.support.length := by rw [p.length_support]; omega
    have vertex (i : ℕ) (hi : i ≤ p.length) (hi' : i < p.support.length) :
        p.getVert i = p.support[i] := by
      have hh := p.getVert_eq_support_get? hi
      simpa only [List.getElem?_eq_getElem hi',Option.some.injEq] using hh
    apply (hp.support_nodup.getElem_inj_iff (hi:=hi') (hj:=hj')).mp
    rw [← vertex i hi hi',← vertex j hj hj']
    exact Subtype.ext he
  · intro i hi
    exact p.adj_getVert_succ hi
  · simp [SimpleGraph.Walk.getVert_zero]
  · simp [SimpleGraph.Walk.getVert_length]
  · intro i
    exact (p.getVert i).property

noncomputable def imagePoints (n : ℕ) (point : ℕ → V) : Finset V :=
  Finset.univ.image (fun i : Fin (n+1) => point i.val)

noncomputable def position (n : ℕ) (point : ℕ → V) (v : V) : ℕ :=
  (Function.invFun (fun i : Fin (n+1) => point i.val) v).val

theorem mem_imagePoints (n : ℕ) (point : ℕ → V) (v : V) :
    v ∈ imagePoints n point ↔ ∃ i ≤ n, point i = v := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i.val,by have := i.isLt; omega,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨i,by omega⟩,Finset.mem_univ _,rfl⟩

theorem position_of_point {n : ℕ} {point : ℕ → V} (h : IndexedPath G n point)
    (i : ℕ) (hi : i ≤ n) : position n point (point i) = i := by
  have inj : Function.Injective (fun j : Fin (n+1) => point j.val) := by
    intro a b hab
    apply Fin.ext
    apply h.inj _ _ _ _ hab <;> have := a.isLt <;> have := b.isLt <;> omega
  have hh := Function.leftInverse_invFun inj (⟨i,by omega⟩ : Fin (n+1))
  exact congrArg Fin.val hh

theorem path_segment (K : Finset V) {n : ℕ} {point : ℕ → V} (h : IndexedPath G n point)
    (hout : ∀ i, point i ∉ K) {p q : V}
    (hp : Adjacent G p (point 0)) (hq : Adjacent G (point n) q) :
    RankedSegment G K (imagePoints n point) (position n point) (n+2) p q := by
  have him (i : ℕ) (hi : i ≤ n) : point i ∈ imagePoints n point :=
    (mem_imagePoints n point _).mpr ⟨i,hi,rfl⟩
  refine ⟨⟨point 0,him 0 (Nat.zero_le _)⟩,?_,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hvm
    obtain ⟨i,_,rfl⟩ := (mem_imagePoints n point _).mp hvm
    exact hout _ hv
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints n point _).mp hv
    rw [position_of_point G h i hi]
    omega
  · intro a ha b hb heq
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints n point _).mp ha
    obtain ⟨j,hj,rfl⟩ := (mem_imagePoints n point _).mp hb
    rw [position_of_point G h i hi,position_of_point G h j hj] at heq
    exact congrArg point heq
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints n point _).mp hv
    rcases i with _|i
    · exact Or.inl hp
    · apply Or.inr
      refine ⟨point i,him i (by omega),h.adj i (by omega),?_⟩
      rw [position_of_point G h i (by omega),position_of_point G h (i+1) hi]
      omega
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints n point _).mp hv
    by_cases he : i=n
    · exact Or.inl (he ▸ hq)
    · apply Or.inr
      refine ⟨point (i+1),him (i+1) (by omega),h.adj i (by omega),?_⟩
      rw [position_of_point G h i hi,position_of_point G h (i+1) (by omega)]
      omega

#print axioms indexed_outside_path
#print axioms path_segment
end TIR2.V80
