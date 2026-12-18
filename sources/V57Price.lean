import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
noncomputable section
namespace TIR2.V57

/-- Price excess of a circuit with `c` corners and `t` stars. -/
def price (c t : ℕ) : ℝ := (c : ℝ)/3 + (t : ℝ)/6 - 1

def flagResidual (f t : ℕ) : ℝ := (f : ℝ) - (t : ℝ)/2

theorem price_scaling (c t : ℕ) : 6 * price c t = ((2*c + t : ℕ) : ℝ) - 6 := by
  push_cast
  unfold price
  ring

theorem tight_catalogue (c t : ℕ) (ht : Even t) (h0 : price c t = 0) :
    (c = 3 ∧ t = 0) ∨ (c = 2 ∧ t = 2) ∨ (c = 1 ∧ t = 4) ∨ (c = 0 ∧ t = 6) := by
  have E := price_scaling c t
  rw [h0] at E
  have R : ((2*c+t : ℕ) : ℝ) = 6 := by linarith
  have M : 2*c+t = 6 := by exact_mod_cast R
  obtain ⟨k, hk⟩ := ht
  omega

theorem positive_price (c t : ℕ) (ht : Even t) (h : 0 < price c t) :
    (1:ℝ)/3 ≤ price c t := by
  have E := price_scaling c t
  have R : (6:ℝ) < ((2*c+t : ℕ) : ℝ) := by linarith
  have N : 6 < 2*c+t := by exact_mod_cast R
  obtain ⟨k,hk⟩ := ht
  have N' : 8 ≤ 2*c+t := by omega
  have R' : (8:ℝ) ≤ ((2*c+t : ℕ) : ℝ) := by exact_mod_cast N'
  linarith

theorem flag_le_size (c t f : ℕ) (h : 2*f ≤ 2*c + 3*t) :
    flagResidual f t ≤ ((c+t : ℕ):ℝ) := by
  have h' : (2:ℝ) * (f:ℝ) ≤ 2*(c:ℝ)+3*(t:ℝ) := by exact_mod_cast h
  simp only [flagResidual, Nat.cast_add]
  linarith

theorem flag_bound_24 (c t f : ℕ) (ht : Even t) (hprice : 0 ≤ price c t)
    (hflag : 2*f ≤ 2*c + 3*t)
    (htight : price c t = 0 → flagResidual f t ≤ 0) :
    flagResidual f t ≤ 24 * price c t := by
  by_cases hz : price c t = 0
  · simpa [hz] using htight hz
  · have hpos := positive_price c t ht (lt_of_le_of_ne hprice (Ne.symm hz))
    have hsize := flag_le_size c t f hflag
    have hc : (0:ℝ) ≤ (c:ℝ) := Nat.cast_nonneg _
    have E := price_scaling c t
    push_cast at hsize E
    linarith

theorem flag_bound_21 (c t f : ℕ) (ht : Even t) (hprice : 0 ≤ price c t)
    (hflag : 2*f ≤ 2*c + 3*t)
    (htight : price c t = 0 → flagResidual f t ≤ 0)
    (height : ¬ (c = 0 ∧ t = 8)) :
    flagResidual f t ≤ 21 * price c t := by
  by_cases hz : price c t = 0
  · simpa [hz] using htight hz
  have hp := positive_price c t ht (lt_of_le_of_ne hprice (Ne.symm hz))
  have hs := flag_le_size c t f hflag
  have E := price_scaling c t
  push_cast at hs E
  have hc : (0:ℝ) ≤ (c:ℝ) := Nat.cast_nonneg _
  by_cases h3 : price c t = 1/3
  · have R : ((2*c+t : ℕ) : ℝ) = 8 := by push_cast; rw [h3] at E; linarith
    have H : 2*c+t = 8 := by exact_mod_cast R
    have C : 1 ≤ c := by omega
    have C' : (1:ℝ) ≤ (c:ℝ) := by exact_mod_cast C
    linarith
  · obtain ⟨k,hk⟩ := ht
    have R : (8:ℝ) < ((2*c+t : ℕ) : ℝ) := by
      have s : 1/3 < price c t := lt_of_le_of_ne hp (Ne.symm h3)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
    have H : 8 < 2*c+t := by exact_mod_cast R
    have H' : 10 ≤ 2*c+t := by omega
    have H'' : (10:ℝ) ≤ ((2*c+t : ℕ) : ℝ) := by exact_mod_cast H'
    push_cast at H''
    linarith

theorem flag_bound_24_nonzero_equality (c t f : ℕ) (ht : Even t)
    (hprice : 0 < price c t) (hflag : 2*f ≤ 2*c + 3*t)
    (hEq : flagResidual f t = 24 * price c t) :
    c = 0 ∧ t = 8 ∧ f = 12 := by
  have hp := positive_price c t ht hprice
  have hs := flag_le_size c t f hflag
  have E := price_scaling c t
  push_cast at hs E
  have hc : (0:ℝ) ≤ (c:ℝ) := Nat.cast_nonneg _
  have C : (c:ℝ) = 0 := by linarith
  have T : (t:ℝ) = 8 := by linarith
  have F : (f:ℝ) = 12 := by unfold flagResidual at hEq; linarith
  exact ⟨by exact_mod_cast C, by exact_mod_cast T, by exact_mod_cast F⟩

section Certificates
variable {C : Type*} [Fintype C]
variable (z : C → ℝ) (c t f : C → ℕ) (n : ℝ)

theorem weighted_price_identity
    (hc : ∑ j, z j * (c j : ℝ) = 3*n)
    (ht : ∑ j, z j * (t j : ℝ) = n) :
    (∑ j, z j * price (c j) (t j)) = 7*n/6 - ∑ j, z j := by
  unfold price
  simp_rw [mul_sub, mul_add, ← mul_div_assoc, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
      hc, ht]
  ring

theorem weighted_flag_identity (ht : ∑ j, z j * (t j : ℝ) = n) :
    (∑ j, z j * flagResidual (f j) (t j)) = (∑ j, z j * (f j : ℝ)) - n/2 := by
  unfold flagResidual
  simp_rw [mul_sub, ← mul_div_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ht]

theorem weighted_flag_price
    (hz : ∀ j, 0 ≤ z j)
    (hc : ∑ j, z j * (c j : ℝ) = 3*n)
    (ht : ∑ j, z j * (t j : ℝ) = n)
    (hf : 3*n/2 ≤ ∑ j, z j * (f j : ℝ))
    (k : ℝ) (hcap : ∀ j, flagResidual (f j) (t j) ≤ k*price (c j) (t j)) :
    n ≤ k*(7*n/6 - ∑ j, z j) := by
  have E : (∑ j, z j * flagResidual (f j) (t j)) ≤ ∑ j, z j * (k*price (c j) (t j)) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hcap j) (hz j))
  simp_rw [mul_left_comm _ k, ← Finset.mul_sum] at E
  rw [weighted_flag_identity z t f n ht, weighted_price_identity z c t n hc ht] at E
  linarith

theorem triangle_free_bound_24
    (hz : ∀ j, 0 ≤ z j)
    (hc : ∑ j, z j * (c j : ℝ) = 3*n)
    (ht : ∑ j, z j * (t j : ℝ) = n)
    (hf : 3*n/2 ≤ ∑ j, z j * (f j : ℝ))
    (hEven : ∀ j, Even (t j)) (hprice : ∀ j, 0 ≤ price (c j) (t j))
    (hcount : ∀ j, 2*f j ≤ 2*c j + 3*t j)
    (htight : ∀ j, price (c j) (t j) = 0 → flagResidual (f j) (t j) ≤ 0) :
    (∑ j, z j) ≤ 9*n/8 := by
  have H := weighted_flag_price z c t f n hz hc ht hf 24
    (fun j => flag_bound_24 _ _ _ (hEven j) (hprice j) (hcount j) (htight j))
  linarith

theorem triangle_free_bound_21
    (hz : ∀ j, 0 ≤ z j)
    (hc : ∑ j, z j * (c j : ℝ) = 3*n)
    (ht : ∑ j, z j * (t j : ℝ) = n)
    (hf : 3*n/2 ≤ ∑ j, z j * (f j : ℝ))
    (hEven : ∀ j, Even (t j)) (hprice : ∀ j, 0 ≤ price (c j) (t j))
    (hcount : ∀ j, 2*f j ≤ 2*c j + 3*t j)
    (htight : ∀ j, price (c j) (t j) = 0 → flagResidual (f j) (t j) ≤ 0)
    (height : ∀ j, ¬ (c j = 0 ∧ t j = 8)) :
    (∑ j, z j) ≤ 47*n/42 := by
  have H := weighted_flag_price z c t f n hz hc ht hf 21
    (fun j => flag_bound_21 _ _ _ (hEven j) (hprice j) (hcount j) (htight j) (height j))
  linarith

theorem saturation_tight
    (hz : ∀ j, 0 ≤ z j) (hprice : ∀ j, 0 ≤ price (c j) (t j))
    (hc : ∑ j, z j * (c j : ℝ) = 3*n) (ht : ∑ j, z j * (t j : ℝ) = n)
    (hopt : ∑ j, z j = 7*n/6) (j : C) (hpos : 0 < z j) :
    price (c j) (t j) = 0 := by
  have e := weighted_price_identity z c t n hc ht
  rw [hopt, sub_self] at e
  have h := Finset.single_le_sum (s := Finset.univ)
    (fun a _ => mul_nonneg (hz a) (hprice a)) (Finset.mem_univ j)
  rw [e] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h hpos) (hprice j)

theorem eight_saturation
    (hz : ∀ j, 0 ≤ z j)
    (hc : ∑ j, z j * (c j : ℝ) = 24)
    (ht : ∑ j, z j * (t j : ℝ) = 8)
    (hf : 12 ≤ ∑ j, z j * (f j : ℝ))
    (hcap : ∀ j, flagResidual (f j) (t j) ≤ 24 * price (c j) (t j))
    (hopt : ∑ j, z j = 9) :
    (∑ j, z j * (f j : ℝ)) = 12 ∧
      ∀ j, 0 < z j → flagResidual (f j) (t j) = 24 * price (c j) (t j) := by
  have E := weighted_price_identity z c t 8 (by linarith) ht
  have F := weighted_flag_identity z t f 8 ht
  have hs : (∑ j, z j * (24 * price (c j) (t j) - flagResidual (f j) (t j))) =
      24*(7*8/6 - 9) - ((∑ j, z j * (f j : ℝ)) - 8/2) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (24:ℝ), ← Finset.mul_sum]
    rw [E, F, hopt]
    <;> ring
  have hi j : 0 ≤ z j * (24*price (c j) (t j) - flagResidual (f j) (t j)) :=
    mul_nonneg (hz j) (sub_nonneg.mpr (hcap j))
  have H : 0 ≤ ∑ j, z j * (24*price (c j) (t j) - flagResidual (f j) (t j)) :=
    Finset.sum_nonneg (fun j _ => hi j)
  rw [hs] at H
  have hff : (∑ j, z j * (f j : ℝ)) = 12 := by linarith
  refine ⟨hff,?_⟩
  intro j hj
  have H' := Finset.single_le_sum (s := Finset.univ) (fun j _ => hi j) (Finset.mem_univ j)
  rw [hs, hff] at H'
  norm_num at H'
  have := nonpos_of_mul_nonpos_right H' hj
  linarith [hcap j]

end Certificates
end TIR2.V57

#print axioms TIR2.V57.tight_catalogue
#print axioms TIR2.V57.flag_bound_24
#print axioms TIR2.V57.flag_bound_21
#print axioms TIR2.V57.flag_bound_24_nonzero_equality
#print axioms TIR2.V57.weighted_price_identity
#print axioms TIR2.V57.triangle_free_bound_24
#print axioms TIR2.V57.triangle_free_bound_21
#print axioms TIR2.V57.saturation_tight
#print axioms TIR2.V57.eight_saturation
