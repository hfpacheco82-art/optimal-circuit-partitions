import TIR3MomentRecover

open scoped BigOperators symmDiff
open TIR2.Walsh
namespace TIR3.MetricMoments
noncomputable section
open Classical

theorem coord_hamming {I : Type*} [Fintype I] [DecidableEq I] (A B : Finset I) :
    hamming (CP05Walsh.coords A + CP05Walsh.coords B) = (A ∆ B).card := by
  let e := Fintype.equivFin I
  have H : Finset.univ.filter (fun i => (CP05Walsh.coords A + CP05Walsh.coords B) i ≠ 0) =
      (A ∆ B).map e.toEmbedding := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Equiv.toEmbedding_apply]
    rw [e.exists_congr_left]
    simp only [Equiv.apply_symm_apply,exists_prop,exists_eq_right]
    change ((if e.symm i ∈ A then 1 else 0) + (if e.symm i ∈ B then 1 else 0) : ZMod 2) ≠ 0 ↔ _
    by_cases ha : e.symm i ∈ A <;> by_cases hb : e.symm i ∈ B <;>
      simp [ha,hb,Finset.mem_symmDiff, show (1 + 1 : ZMod 2) = 0 by decide]
  simpa only [hamming, H, Finset.card_map]

theorem metric_transport {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    (e : Finset I ≃ P) (d : P → P → ℝ)
    (hd : ∀ A B, d (e A) (e B) = 2 * ((A ∆ B).card : ℝ))
    (p : P → ℝ) (j : ℕ) (B : Finset I) :
    (∑ x, p x * (d x (e B)/2)^j) =
      moment (p ∘ e ∘ (CP05Walsh.coords (Ω := I)).symm) j (CP05Walsh.coords B) := by
  rw [← e.sum_comp, moment, ← (CP05Walsh.coords (Ω := I)).sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  simp only [Function.comp_apply,Equiv.symm_apply_apply,hd,coord_hamming]
  rw [mul_comm (2 : ℝ),mul_div_cancel_right₀ _ (by norm_num)]

#print axioms coord_hamming
#print axioms metric_transport
end
end TIR3.MetricMoments
