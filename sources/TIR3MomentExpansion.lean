import TIR3MomentDiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open TIR2.Walsh
namespace TIR3.MetricMoments
noncomputable section

variable {m : ℕ}

/-- For a finite list of draws, enforcing the same bit twice is redundant.
Consequently the power of Hamming weight splits into cylinders of distinct indices. -/
theorem hamming_power_cylinders (x : G m) (k : ℕ) :
    (hamming x : ℝ)^k =
      ∑ f : Fin k → Fin m, if ∀ i ∈ Finset.univ.image f, x i ≠ 0 then (1 : ℝ) else 0 := by
  classical
  have h : (hamming x : ℝ) = ∑ j : Fin m, if x j ≠ 0 then (1 : ℝ) else 0 := by
    unfold hamming
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp
  rw [h, Finset.sum_pow', Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : ∀ j, x (f j) ≠ 0
  · have H : ∀ j ∈ Finset.univ.image f, x j ≠ 0 := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact hf i
    simp [hf,H]
  · push_neg at hf
    obtain ⟨i,hi⟩ := hf
    have H : ¬ ∀ j ∈ Finset.univ.image f, x j ≠ 0 := fun h =>
      h _ (Finset.mem_image_of_mem f (Finset.mem_univ i)) hi
    rw [if_neg H]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

#print axioms hamming_power_cylinders
end
end TIR3.MetricMoments
