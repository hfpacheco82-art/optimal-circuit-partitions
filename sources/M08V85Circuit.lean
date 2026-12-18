import M06BridgePhysical
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators
namespace M08.V85
open Finset

abbrev F₂ := ZMod 2

section
variable {P E : Type*} [DecidableEq P]
variable (σ : P → E → F₂)

/-- Nonempty inclusion-minimal zero-syndrome set of occurrences. -/
def Circuit (S : Finset P) : Prop :=
  S.Nonempty ∧ (∀ e, ∑ p ∈ S, σ p e = 0) ∧
  ∀ A ⊆ S, A.Nonempty → (∀ e, ∑ p ∈ A, σ p e = 0) → A = S

/-- An exact GF(2) certificate: each pair of occurrence indicators agrees in
every zero-syndrome subset. Coefficients are just a finite set of edge rows. -/
theorem circuit_of_pair_witnesses [DecidableEq E] (S : Finset P)
    (hn : S.Nonempty) (hz : ∀ e, ∑ p ∈ S, σ p e = 0)
    (p₀ : P) (h₀ : p₀ ∈ S)
    (cert : P → Finset E)
    (hc : ∀ q ∈ S, ∀ p ∈ S,
      ∑ e ∈ cert q, σ p e = (if p = p₀ then 1 else 0) + (if p = q then 1 else 0)) :
    Circuit σ S := by
  refine ⟨hn,hz,?_⟩
  intro A hAS hnA hA
  have H (q : P) (hq : q ∈ S) :
      ((if p₀ ∈ A then 1 else 0) : F₂) + (if q ∈ A then 1 else 0) = 0 := by
    have hh : ∑ p ∈ A, ∑ e ∈ cert q, σ p e = 0 := by
      rw [Finset.sum_comm]
      simp only [hA, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun p hp => hc q hq p (hAS hp)),
      Finset.sum_add_distrib] at hh
    simpa [Finset.sum_ite_eq'] using hh
  have hp₀ : p₀ ∈ A := by
    obtain ⟨q,hq⟩ := hnA
    by_contra hp
    simpa [hp,hq] using H q (hAS hq)
  apply le_antisymm hAS
  intro q hq
  by_contra hnq
  simpa [hp₀,hnq] using H q hq

end

#print axioms circuit_of_pair_witnesses
end M08.V85
