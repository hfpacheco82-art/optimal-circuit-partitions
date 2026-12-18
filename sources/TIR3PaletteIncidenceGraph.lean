import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

namespace TIR3.PaletteIncidenceGraph
open Finset SimpleGraph

variable {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
  [DecidableEq V] [DecidableEq I] [DecidableEq C]

def incidence (row : I → Finset C) : SimpleGraph (I ⊕ C) where
  Adj
    | .inl i, .inr c => c ∈ row i
    | .inr c, .inl i => c ∈ row i
    | _, _ => False
  symm := by intro x y; cases x <;> cases y <;> exact id
  loopless := by intro x; cases x <;> exact id

instance (row : I → Finset C) : DecidableRel (incidence row).Adj := by
  intro u v
  cases u <;> cases v <;> change Decidable (_)
  all_goals first | exact isFalse id | exact inferInstanceAs (Decidable (_ ∈ row _))

theorem incidence_edge_count (row : I → Finset C) :
    (incidence row).edgeFinset.card = ∑ i, (row i).card := by
  classical
  let pairs : Finset (I × C) := univ.filter fun p => p.2 ∈ row p.1
  have he : pairs.card = (incidence row).edgeFinset.card := by
    refine card_bij (fun p _ => Sym2.mk (Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
    · intro p hp
      exact mem_edgeFinset.mpr (mem_filter.mp hp).2
    · intro a ha b hb hab
      rcases Sym2.mk_eq_mk_iff.mp hab with h | h
      · exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
          (Sum.inr.inj (congrArg Prod.snd h))
      · cases congrArg Prod.fst h
    · intro e he
      obtain ⟨x,y⟩ := e
      have hh := mem_edgeFinset.mp he
      cases x with
      | inl i =>
        cases y with
        | inl j => exact False.elim hh
        | inr c => exact ⟨(i,c),mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
      | inr c =>
        cases y with
        | inl i =>
          refine ⟨(i,c),mem_filter.mpr ⟨mem_univ _,hh⟩,?_⟩
          exact (Sym2.mk_prod_swap_eq (p := (Sum.inl i, Sum.inr c))).symm
        | inr c' => exact False.elim hh
  have hf : pairs.card = ∑ i : I, (pairs.filter fun p => p.1 = i).card :=
    card_eq_sum_card_fiberwise (by intro p hp; exact mem_univ p.1)
  have hc (i : I) : (pairs.filter fun p => p.1 = i).card = (row i).card := by
    refine card_bij' (fun p _ => p.2) (fun c _ => (i,c)) ?_ ?_ ?_ ?_
    · intro p hp
      have hi := (mem_filter.mp hp).2
      have hm := (mem_filter.mp (mem_filter.mp hp).1).2
      simpa only [hi] using hm
    · intro c hc
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩
    · intro p hp
      exact Prod.ext (mem_filter.mp hp).2.symm rfl
    · intro c hc
      rfl
  simpa only [hc] using he.symm.trans hf

/-- Palette-intersection paths lift to walks in the bipartite graph. -/
theorem lift_palette_path (H : SimpleGraph V) (comp : V → I)
    (pal : V → Finset C) (row : I → Finset C)
    (includes : ∀ v, pal v ⊆ row (comp v))
    (overlap : ∀ {u v}, H.Adj u v → ∃ c ∈ pal u, c ∈ pal v)
    {u v : V} (p : H.Walk u v) :
    (incidence row).Reachable (.inl (comp u)) (.inl (comp v)) := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b z h p ih =>
    obtain ⟨c,ha,hb⟩ := overlap h
    have e₁ : (incidence row).Adj (.inl (comp a)) (.inr c) := includes _ ha
    have e₂ : (incidence row).Adj (.inr c) (.inl (comp b)) := includes _ hb
    exact e₁.reachable.trans (e₂.reachable.trans ih)

theorem connected_incidence (H : SimpleGraph V) (hc : H.Connected)
    (comp : V → I) (surj : Function.Surjective comp)
    (pal : V → Finset C) (row : I → Finset C)
    (includes : ∀ v, pal v ⊆ row (comp v))
    (overlap : ∀ {u v}, H.Adj u v → ∃ c ∈ pal u, c ∈ pal v)
    (all : ∀ c, ∃ i, c ∈ row i) :
    (incidence row).Connected := by
  obtain ⟨root⟩ := hc.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl (comp root),?_⟩
  have reach (i : I) : (incidence row).Reachable (.inl (comp root)) (.inl i) := by
    obtain ⟨v,rfl⟩ := surj i
    obtain ⟨p⟩ := hc root v
    exact lift_palette_path H comp pal row includes overlap p
  intro x
  cases x with
  | inl i => exact reach i
  | inr c =>
    obtain ⟨i,hi⟩ := all c
    exact (reach i).trans (Adj.reachable (G := incidence row) hi)

/-- The edge-count squeeze from Lemma 8.2 forces a tree and excludes the
components of order at least three. The application must derive the two
class counts and the upper incidence-capacity budget. -/
theorem tree_from_capacity (row : I → Finset C) (hc : (incidence row).Connected)
    (k a p big : ℕ) (hcomp : Fintype.card I = a + p + big)
    (hcol : Fintype.card C = k + 1)
    (upper : (∑ i, (row i).card) ≤ k + a + p) :
    big = 0 ∧ (incidence row).IsTree := by
  classical
  have hn := hc.card_vert_le_card_edgeSet_add_one
  have hv : Nat.card (I ⊕ C) = a + p + big + (k + 1) := by
    simp [Nat.card_eq_fintype_card, hcomp, hcol]
  have he : Nat.card (incidence row).edgeSet = ∑ i, (row i).card := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, incidence_edge_count]
  rw [hv, he] at hn
  refine ⟨by omega, isTree_iff_connected_and_card.mpr ⟨hc,?_⟩⟩
  rw [he,hv]
  omega

end TIR3.PaletteIncidenceGraph

#print axioms TIR3.PaletteIncidenceGraph.incidence_edge_count
#print axioms TIR3.PaletteIncidenceGraph.connected_incidence
#print axioms TIR3.PaletteIncidenceGraph.tree_from_capacity
