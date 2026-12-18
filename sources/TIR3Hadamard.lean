import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic

open scoped BigOperators Matrix
namespace TIR3.Denominator

theorem hadamard_binary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    |A.det| ≤ (Real.sqrt n)^n := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun j => (WithLp.equiv 2 _).symm (A.col j)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    Module.finrank_eq_card_basis e.toBasis
  let g := gramSchmidtOrthonormalBasis hd f
  have hm : e.toBasis.toMatrix f = A := by
    ext i j
    change e.repr (f j) i = A i j
    rw [EuclideanSpace.basisFun_repr]
    rfl
  have hdet : A.det = e.toBasis.det g * g.toBasis.det f := by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_mul]
    change A.det = (e.toBasis.toMatrix ⇑g.toBasis * g.toBasis.toMatrix f).det
    rw [Basis.toMatrix_mul_toMatrix, hm]
  have hg : |e.toBasis.det g| = 1 := by
    rw [← Real.norm_eq_abs]
    exact e.det_to_matrix_orthonormalBasis g
  have hf (j : Fin n) : ‖f j‖ ≤ Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      (∑ i : Fin n, ‖f j i‖ ^ 2) ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change ‖A i j‖ ^ 2 ≤ (1 : ℝ)
        rcases hA i j with h | h <;> simp [h]
      _ = n := by simp
  rw [hdet, abs_mul, hg, one_mul, show g.toBasis.det f = ∏ i, inner (g i) (f i) from
    gramSchmidtOrthonormalBasis_det hd f, Finset.abs_prod]
  calc
    (∏ i : Fin n, |inner (g i) (f i)|) ≤ ∏ _i : Fin n, Real.sqrt n := by
      apply Finset.prod_le_prod
      · exact fun _ _ => abs_nonneg _
      · intro i _
        rw [← Real.norm_eq_abs]
        calc
          ‖inner (g i) (f i)‖ ≤ ‖g i‖ * ‖f i‖ := norm_inner_le_norm _ _
          _ ≤ Real.sqrt n := by simpa [g.norm_eq_one] using hf i
    _ = _ := by simp

#print axioms hadamard_binary
end TIR3.Denominator
