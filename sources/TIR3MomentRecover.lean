import TIR3MomentSupport

open scoped BigOperators
open TIR2.Walsh
namespace TIR3.MetricMoments
noncomputable section
set_option maxHeartbeats 1400000
variable {m : ℕ}

theorem kernel_nonzero_iff {k : ℕ} (hm : 0 < m) (a : G m) :
    hat (fun x => (hamming x : ℝ)^k) a ≠ 0 ↔ (degreeSupport a).card ≤ k := by
  classical
  rw [power_spectrum]
  let F (f : Fin k → Fin m) := if degreeSupport a ⊆ Finset.univ.image f then
    (2 : ℝ)^(m-(Finset.univ.image f).card) else 0
  change (-1 : ℝ) ^ (degreeSupport a).card * (∑ f, F f) ≠ 0 ↔ _
  have hc (f : Fin k → Fin m) : (Finset.univ.image f).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  constructor
  · intro hn
    by_contra H
    have h (f : Fin k → Fin m) : F f = 0 := by
      apply if_neg
      exact fun hf => H ((Finset.card_le_card hf).trans (hc f))
    exact hn (by simp [h])
  · intro H
    let S := degreeSupport a
    let e : Fin S.card ≃ S := (Finset.equivFin S).symm
    let f (j : Fin k) : Fin m := if h : j.val < S.card then (e ⟨j.val,h⟩).val else ⟨0,hm⟩
    have hf : S ⊆ Finset.univ.image f := by
      intro i hi
      let p := e.symm ⟨i,hi⟩
      refine Finset.mem_image.mpr ⟨⟨p.val,p.isLt.trans_le H⟩,Finset.mem_univ _,?_⟩
      simp only [f, dif_pos p.isLt]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
    have hp : 0 < F f := by
      dsimp [F]
      rw [if_pos hf]
      positivity
    have hn (f : Fin k → Fin m) : 0 ≤ F f := by dsimp [F]; split <;> positivity
    have hs : 0 < ∑ f, F f :=
      lt_of_lt_of_le hp (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ f))
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hs.ne'

theorem identifiability_fixed {k : ℕ} (hm : 0 < m) (p p' : G m → ℝ) :
    moment p k = moment p' k ↔
      ∀ a, (degreeSupport a).card ≤ k → hat p a = hat p' a := by
  constructor
  · intro H a ha
    have he := congrArg (fun q => hat q a) H
    simp only [moment_diagonal] at he
    exact mul_right_cancel₀ ((kernel_nonzero_iff hm a).2 ha) he
  · intro H
    have he : hat (moment p k) = hat (moment p' k) := by
      funext a
      rw [moment_diagonal,moment_diagonal]
      by_cases ha : (degreeSupport a).card ≤ k
      · rw [H a ha]
      · have h0 := not_ne_iff.mp (fun hz => ha ((kernel_nonzero_iff hm a).1 hz))
        simp [h0]
    funext x
    apply mul_left_cancel₀ (show (Fintype.card (G m) : ℝ) ≠ 0 by rw [card_G]; positivity)
    rw [← inversion (moment p k) x, ← inversion (moment p' k) x, he]

theorem identifiability_all {k : ℕ} (hm : 0 < m) (p p' : G m → ℝ) :
    (∀ j ≤ k, moment p j = moment p' j) ↔
      ∀ a, (degreeSupport a).card ≤ k → hat p a = hat p' a := by
  constructor
  · exact fun h => (identifiability_fixed hm p p').1 (h k le_rfl)
  · intro h j hj
    exact (identifiability_fixed hm p p').2 (fun a ha => h a (ha.trans hj))

#print axioms kernel_nonzero_iff
#print axioms identifiability_fixed
#print axioms identifiability_all
end
end TIR3.MetricMoments
