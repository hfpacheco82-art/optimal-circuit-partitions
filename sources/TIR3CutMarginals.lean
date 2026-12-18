import TIR3MomentPhysical
import TIR3RegionalExtend

open scoped BigOperators symmDiff
namespace TIR3.MetricMoments
noncomputable section
open Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

def cutProb (p : Finset I → ℝ) (i : I) : ℝ := event p fun x => i ∈ x

def distanceMean (p : Finset I → ℝ) (b : Finset I) : ℝ :=
  ∑ x, p x * ((x ∆ b).card : ℝ)

theorem singleton_change (x : Finset I) (i : I) :
    ((x ∆ {i}).card : ℝ) - (x.card : ℝ) = if i ∈ x then -1 else 1 := by
  by_cases hi : i ∈ x
  · have he : x ∆ {i} = x \ {i} := by
      ext j; by_cases h : j = i <;> simp [Finset.mem_symmDiff,h,hi]
    have hcard : ((x \ {i}).card : ℝ) + 1 = (x.card : ℝ) := by
      exact_mod_cast (show (x \ {i}).card + 1 = x.card by
        simpa using Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hi))
    rw [he,if_pos hi]
    linarith
  · have he : x ∆ {i} = insert i x := by
      ext j; by_cases h : j = i <;> simp [Finset.mem_symmDiff,h,hi]
    rw [he,Finset.card_insert_of_not_mem hi]
    simp [hi]

theorem first_moment_marginal {p : Finset I → ℝ} (hp : IsLaw p) (i : I) :
    distanceMean p {i} - distanceMean p ∅ = 1 - 2 * cutProb p i := by
  unfold distanceMean
  rw [← Finset.sum_sub_distrib]
  have H (x : Finset I) :
      p x * ((x ∆ {i}).card : ℝ) - p x * ((x ∆ ∅).card : ℝ) =
      p x - 2 * (if i ∈ x then p x else 0) := by
    have h : x ∆ (∅ : Finset I) = x := by ext j; simp [Finset.mem_symmDiff]
    rw [h,← mul_sub,singleton_change]
    by_cases hi : i ∈ x <;> simp [hi] <;> ring
  simp_rw [H,Finset.sum_sub_distrib,← Finset.mul_sum,hp.2]
  congr 1
  congr 1
  unfold cutProb event
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : i ∈ x <;> simp [hx]

theorem marginals_determine_means {p q : Finset I → ℝ} (hp : IsLaw p) (hq : IsLaw q) (h : ∀ i, cutProb p i = cutProb q i) :
    distanceMean p = distanceMean q := by
  have H (d : Finset I → ℝ) (b : Finset I) : distanceMean d b =
      ∑ i : I, if i ∈ b then event d (fun x => i ∉ x) else cutProb d i := by
    unfold distanceMean
    have hh (x : Finset I) : ((x ∆ b).card : ℝ) = ∑ i : I, if i ∈ x ∆ b then (1 : ℝ) else 0 := by
      rw [Finset.card_eq_sum_ones,Nat.cast_sum]
      have he : Finset.univ.filter (fun i => i ∈ x ∆ b) = x ∆ b := by ext i; simp
      rw [← he,Finset.sum_filter]
      simp
    simp_rw [hh,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ b <;> simp only [hi,if_true,if_false,cutProb,event] <;>
      apply Finset.sum_congr rfl <;> intro x _ <;>
      by_cases hx : i ∈ x <;> simp [Finset.mem_symmDiff,hi,hx]
  funext b
  rw [H,H]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ b
  · simp only [hi,if_true,event_compl hp,event_compl hq]
    exact congrArg (fun x : ℝ => 1-x) (h i)
  · simp [hi,h i]

#print axioms first_moment_marginal
#print axioms marginals_determine_means
end
end TIR3.MetricMoments
