import Mathlib.Tactic
import TIR3PaletteRedundancy

namespace TIR3.PaletteExploration

variable {α : Type*} [DecidableEq α]

/-- A tricoloured overlap already seen leaves at most one new colour in a
four-colour palette. -/
theorem one_new_colour (old p edge : Finset α)
    (ho : edge ⊆ old) (hp : edge ⊆ p) (h₃ : edge.card = 3)
    (h₄ : p.card ≤ 4) :
    (old ∪ p).card ≤ old.card + 1 := by
  have he : edge ⊆ old ∩ p := Finset.subset_inter ho hp
  have hc := Finset.card_le_card he
  have hu := Finset.card_union_add_card_inter (s := old) (t := p)
  omega

/-- Two already seen edge labels that exhaust a palette add no new colour. -/
theorem no_new_colour (old p e₁ e₂ : Finset α)
    (h₁ : e₁ ⊆ old) (h₂ : e₂ ⊆ old) (hp : p ⊆ e₁ ∪ e₂) :
    old ∪ p = old := by
  exact Finset.union_eq_left.mpr (hp.trans (Finset.union_subset h₁ h₂))

/-- The arithmetic squeezing step of Lemma 8.2, separate from the proof
that the incidence graph is connected. -/
theorem equality_counts (k r p q e : ℕ)
    (lower : k + r + p + q ≤ e) (upper : e ≤ k + r + p) :
    q = 0 ∧ e = k + r + p := by omega

end TIR3.PaletteExploration

#print axioms TIR3.PaletteExploration.one_new_colour
#print axioms TIR3.PaletteExploration.no_new_colour
#print axioms TIR3.PaletteExploration.equality_counts
