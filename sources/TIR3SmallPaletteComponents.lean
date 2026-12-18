import TIR3RootedExploration

namespace TIR3.SmallPaletteComponents
open Finset SimpleGraph
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem singleton_component (n : Fintype.card V = 1)
    (pal : V → Finset C) (hzero : ∀ v, G.degree v = 0 → (pal v).card ≤ 2) :
    ((univ : Finset V).biUnion pal).card ≤ 2 := by
  obtain ⟨a, hall⟩ := Fintype.card_eq_one_iff.mp n
  have he : (univ : Finset V).biUnion pal = pal a := by
    ext x
    constructor
    · intro h
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp h
      simpa only [hall y] using hy
    · intro h; exact mem_biUnion.mpr ⟨a,mem_univ _,h⟩
  have hh := G.degree_lt_card_verts a
  rw [n] at hh
  rw [he]
  exact hzero a (by omega)

theorem pair_component (hc : G.Connected) (n : Fintype.card V = 2)
    (pal : V → Finset C) (label : V → V → Finset C)
    (hsmall : ∀ v, G.degree v ≤ 2 → (pal v).card ≤ 3)
    (hlabel : ∀ {u v}, G.Adj u v → (label u v).card = 3 ∧
      label u v ⊆ pal u ∧ label u v ⊆ pal v) :
    ((univ : Finset V).biUnion pal).card ≤ 3 := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let a : V := Classical.choice hc.nonempty
  obtain ⟨r, hr⟩ := exists_ne a
  obtain ⟨b, hab, _⟩ := TIR3.RootedExploration.adjacent_predecessor G hc (Ne.symm hr)
  have ab := G.ne_of_adj hab
  have allv (v : V) : v = a ∨ v = b := by
    by_contra! h
    have hh := (card_le_univ (s := ({v,a,b} : Finset V)))
    simp [h.1,h.2,ab,n] at hh
  have cap (v : V) : (pal v).card ≤ 3 := hsmall v (by
    have h := G.degree_lt_card_verts v; omega)
  obtain ⟨h3, ha, hb⟩ := hlabel hab
  have ea := eq_of_subset_of_card_le ha (by rw [h3]; exact cap a)
  have eb := eq_of_subset_of_card_le hb (by rw [h3]; exact cap b)
  apply (card_le_card ?_).trans (cap a)
  intro x hx
  obtain ⟨v, _, hv⟩ := mem_biUnion.mp hx
  rcases allv v with rfl | rfl
  · exact hv
  · rw [← ea, eb]; exact hv

end TIR3.SmallPaletteComponents

#print axioms TIR3.SmallPaletteComponents.singleton_component
#print axioms TIR3.SmallPaletteComponents.pair_component
