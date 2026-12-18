import TIR3StirlingRegroup
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace TIR3.StirlingRegroup
open Classical
open scoped BigOperators
noncomputable section

theorem normalized_image_weights {m : ℕ} (k : ℕ) (S : Finset (Fin m)) :
    (∑ f : Fin k → Fin m, if S ⊆ Finset.univ.image f then
      (2 : ℝ)^(m-(Finset.univ.image f).card) else 0) / (2 : ℝ)^m =
    ∑ l ∈ Finset.Icc S.card (min k m),
      ((m-S.card).choose (l-S.card) * (l.factorial * stirlingSecond k l) : ℕ) / (2 : ℝ)^l := by
  rw [sum_image_weights k S (fun l => (2 : ℝ)^(m-l)), div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  have h : l ≤ m := (Finset.mem_Icc.mp hl).2.trans (min_le_right k m)
  have he : (2 : ℝ)^m = (2 : ℝ)^l * (2 : ℝ)^(m-l) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [← div_eq_mul_inv, nsmul_eq_mul, he]
  exact mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)

#print axioms normalized_image_weights
end
end TIR3.StirlingRegroup
