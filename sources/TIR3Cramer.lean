import TIR3Hadamard
import TIR3ProductExtrema
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix
namespace TIR3.Denominator

theorem cramer_binary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (b : Fin n → ℤ) (z : Fin n → ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hd : A.det ≠ 0)
    (hz : (A.map (Int.castRingHom ℝ)).mulVec z = fun i => (b i : ℝ)) :
    |(A.det : ℝ)| ≤ (Real.sqrt n)^n ∧
      ∃ q : Fin n → ℚ, ∀ i, (q i : ℝ) = z i ∧ (q i).den ∣ A.det.natAbs := by
  let f := Int.castRingHom ℝ
  have hdet : (A.map f).det = (A.det : ℝ) := (f.map_det A).symm
  have hdR : (A.det : ℝ) ≠ 0 := by exact_mod_cast hd
  constructor
  · rw [← hdet]
    apply hadamard_binary
    intro i j
    change (A i j : ℝ) = 0 ∨ (A i j : ℝ) = 1
    rcases hA i j with h | h <;> simp [h]
  · refine ⟨fun i => Rat.divInt (A.cramer b i) A.det, fun i => ⟨?_, ?_⟩⟩
    · have hc : (A.cramer b i : ℝ) = (A.map f).cramer (fun j => (b j : ℝ)) i := by
        rw [Matrix.cramer_apply, Matrix.cramer_apply, show ((A.updateCol i b).det : ℝ) = ((A.updateCol i b).map f).det from (f.map_det _)]
        congr 1
        ext a j
        by_cases hj : j = i <;> simp [Matrix.updateCol, hj]
      rw [Rat.cast_divInt_of_ne_zero _ hdR, hc, ← hz, Matrix.cramer_eq_adjugate_mulVec,
        Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, hdet]
      exact (div_eq_iff hdR).2 (mul_comm _ _)
    · exact TIR3.Support.denominator_divides_int_bound _ _

#print axioms cramer_binary
end TIR3.Denominator
