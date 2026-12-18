import TIR3MomentQueryCount

open scoped BigOperators
open TIR2.Walsh
namespace TIR3.MetricMoments
noncomputable section
open Classical
variable {m : ℕ}

def topChar : G m := fun _ => 1

theorem full_degree : degreeSupport (topChar (m := m)) = Finset.univ := by
  ext i
  simp [degreeSupport,topChar]

theorem top_ne_zero (hm : 0 < m) : topChar (m := m) ≠ 0 := by
  intro h
  have h' := congrFun h (⟨0,hm⟩ : Fin m)
  change (1 : ZMod 2) = 0 at h'
  exact one_ne_zero h'

def parityLaw (s : ℝ) (x : G m) : ℝ :=
  uniform m x * (1 + s * chi topChar x)

theorem parity_law (hm : 0 < m) {s : ℝ} (hs : s = 1 ∨ s = -1) : IsLaw (parityLaw (m := m) s) := by
  refine ⟨fun x => ?_,?_⟩
  · have hc := chi_cases topChar x
    rcases hs with rfl | rfl <;> rcases hc with h | h <;>
      simp [parityLaw,h,(uniform_pos x).le]
  · simp only [parityLaw,uniform, mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_chi, if_neg (top_ne_zero hm),mul_zero,add_zero]
    exact (uniform_law m).2

theorem parity_signed {a : G m} (hs : a ≠ topChar) :
    hat (parityLaw (m := m) 1) a = hat (parityLaw (-1)) a := by
  have H : (∑ x : G m, chi topChar x * chi a x) = 0 := by
    calc
      _ = ∑ x : G m, chi x topChar * chi x a := Finset.sum_congr rfl (fun x _ => by rw [chi_symm topChar x,chi_symm a x])
      _ = 0 := by rw [orthogonality,if_neg (Ne.symm hs)]
  have Hlaw (s : ℝ) : hat (parityLaw (m := m) s) a =
      (Fintype.card (G m) : ℝ)⁻¹ * (∑ x, chi a x) := by
    unfold hat
    have h (x : TIR2.Walsh.G m) : parityLaw s x * chi a x =
        (Fintype.card (TIR2.Walsh.G m) : ℝ)⁻¹ * chi a x +
        ((Fintype.card (TIR2.Walsh.G m) : ℝ)⁻¹*s) * (chi topChar x * chi a x) := by
      unfold parityLaw uniform
      ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,H,mul_zero,add_zero]
  exact (Hlaw 1).trans (Hlaw (-1)).symm

theorem even_odd_example (hm : 0 < m) :
    IsLaw (parityLaw (m := m) 1) ∧ IsLaw (parityLaw (m := m) (-1)) ∧
      (∀ x : G m, (parityLaw 1 x = 0 ↔ Odd (hamming x)) ∧
        (parityLaw (-1) x = 0 ↔ ¬ Odd (hamming x))) ∧
      ∀ j < m, moment (parityLaw (m := m) 1) j = moment (parityLaw (-1)) j := by
  refine ⟨parity_law hm (Or.inl rfl),parity_law hm (Or.inr rfl), ?_,?_⟩
  · intro x
    have H : chi topChar x = if Odd (hamming x) then (-1 : ℝ) else 1 := by
      have hcast : dot topChar x = ((hamming x : ℕ) : ZMod 2) := by
        unfold dot hamming
        rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hc (x i) with h | h <;> simp [topChar,h]
      rw [chi,hcast,bitSign]
      by_cases h : Odd (hamming x)
      · have h1 := ZMod.eq_one_iff_odd.mpr h
        simp [h,h1]
      · have h0 : ((hamming x : ℕ) : ZMod 2) = 0 := by
          have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          exact (hc _).resolve_right (fun hh => h (ZMod.eq_one_iff_odd.mp hh))
        simp [h,h0]
    have hu := (uniform_pos x).ne'
    by_cases h : Odd (hamming x) <;> norm_num [parityLaw,H,h,hu]
  · intro j hj
    apply (identifiability_fixed hm _ _).2
    intro a ha
    apply parity_signed
    intro h
    subst a
    rw [full_degree,Finset.card_univ,Fintype.card_fin] at ha
    omega

#print axioms even_odd_example
end
end TIR3.MetricMoments
