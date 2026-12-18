import TIR3MomentCylinderSpectrum

open scoped BigOperators
open TIR2.Walsh
namespace TIR3.MetricMoments
noncomputable section
set_option maxHeartbeats 1300000
variable {m : ℕ}

def degreeSupport (a : G m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => a i ≠ 0)

theorem cylinder_spectrum_by_degree (D : Finset (Fin m)) (a : G m) :
    hat (cylinder D) a = if degreeSupport a ⊆ D then
      (-1 : ℝ)^(degreeSupport a).card * (2 : ℝ)^(m-D.card) else 0 := by
  classical
  rw [cylinder_spectrum]
  by_cases h : degreeSupport a ⊆ D
  · rw [if_pos h]
    trans (∏ i : Fin m, (if i ∈ degreeSupport a then (-1 : ℝ) else 1) *
      (if i ∈ D then (1 : ℝ) else 2))
    · apply Finset.prod_congr rfl
      intro i _
      have hi : i ∈ degreeSupport a ↔ a i ≠ 0 := by simp [degreeSupport]
      by_cases ha : a i = 0
      · by_cases hd : i ∈ D <;> simp [ha,hd,hi,bitSign]
      · have hd : i ∈ D := h (hi.mpr ha)
        simp [ha,hd,hi,bitSign]
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one, one_mul, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    have hD : (Finset.univ.filter (fun i => i ∉ D)) = Dᶜ := by ext i; simp
    rw [hD, Finset.card_compl, Fintype.card_fin]
  · rw [if_neg h]
    have hh : ¬ ∀ i ∈ degreeSupport a, i ∈ D := h
    push_neg at hh
    obtain ⟨i,hi,hD⟩ := hh
    have ha : a i ≠ 0 := by simpa [degreeSupport] using hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ha,hD])

theorem power_spectrum (k : ℕ) (a : G m) :
    hat (fun x => (hamming x : ℝ)^k) a =
      (-1 : ℝ)^(degreeSupport a).card * ∑ f : Fin k → Fin m,
        if degreeSupport a ⊆ Finset.univ.image f then (2 : ℝ)^(m-(Finset.univ.image f).card) else 0 := by
  classical
  unfold hat
  have h (x : G m) : (hamming x : ℝ)^k =
      ∑ f : Fin k → Fin m, cylinder (Finset.univ.image f) x := hamming_power_cylinders x k
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  change hat (cylinder (Finset.univ.image f)) a = _
  rw [cylinder_spectrum_by_degree]
  split <;> simp_all

#print axioms cylinder_spectrum_by_degree
#print axioms power_spectrum
end
end TIR3.MetricMoments
