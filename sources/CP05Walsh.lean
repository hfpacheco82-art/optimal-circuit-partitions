import Walsh
import Mathlib.Data.Fintype.Powerset

namespace CP05Walsh
open scoped BigOperators
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Identification of occurrence subsets with binary coordinates. -/
def coords : Finset Ω ≃ TIR2.Walsh.G (Fintype.card Ω) where
  toFun A i := if (Fintype.equivFin Ω).symm i ∈ A then 1 else 0
  invFun x := Finset.univ.filter (fun i => x (Fintype.equivFin Ω i) = 1)
  left_inv A := by
    ext i
    by_cases h : i ∈ A <;> simp [h]
  right_inv x := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    generalize x i = b
    fin_cases b <;> decide

def chi (H A : Finset Ω) : ℝ := if Odd (H ∩ A).card then -1 else 1

def reading (z : Finset Ω → ℝ) (H : Finset Ω) : ℝ :=
  ∑ A, if Odd (H ∩ A).card then z A else 0

def walsh (z : Finset Ω → ℝ) (H : Finset Ω) : ℝ :=
  ∑ A, z A * chi H A

def antisym (z : Finset Ω → ℝ) (A : Finset Ω) : ℝ := z A - z Aᶜ

omit [Fintype Ω] in
theorem chi_eq_neg_one_pow (H A : Finset Ω) :
    chi H A = (-1 : ℝ) ^ (H ∩ A).card := by
  rcases Nat.even_or_odd (H ∩ A).card with h|h
  · rw [h.neg_one_pow]
    simp [chi, Nat.not_odd_iff_even.mpr h]
  · rw [h.neg_one_pow]
    simp [chi, h]

theorem coords_dot (H A : Finset Ω) :
    TIR2.Walsh.dot (coords H) (coords A) = ((H ∩ A).card : ZMod 2) := by
  unfold TIR2.Walsh.dot
  refine (Equiv.sum_comp (Fintype.equivFin Ω) _).symm.trans ?_
  simp only [coords, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  calc
    _ = ∑ i : Ω, if i ∈ H ∩ A then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ H <;> by_cases a : i ∈ A <;> simp [h,a]
    _ = _ := by
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun i => i ∈ H ∩ A)) = H ∩ A := by
        ext i; simp
      rw [hf]
      simp

theorem chi_coords (H A : Finset Ω) :
    chi H A = TIR2.Walsh.chi (coords H) (coords A) := by
  rw [TIR2.Walsh.chi, coords_dot]
  have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rcases Nat.even_or_odd (H ∩ A).card with h|h
  · simp [chi, TIR2.Walsh.bitSign, Nat.not_odd_iff_even.mpr h,
      natCast_eq_zero_of_even_of_two_eq_zero h h2]
  · simp [chi, TIR2.Walsh.bitSign, h, natCast_eq_one_of_odd_of_two_eq_zero h h2]

theorem chi_compl_all (H A : Finset Ω) : chi H Aᶜ = chi H A * chi H Finset.univ := by
  have E : coords Aᶜ = coords A + coords (Finset.univ : Finset Ω) := by
    funext i
    have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    have h11 : (1 : ZMod 2) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
    by_cases h : (Fintype.equivFin Ω).symm i ∈ A <;> simp [coords, h, h11]
  rw [chi_coords, E, TIR2.Walsh.chi_add, ← chi_coords, ← chi_coords]

theorem odd_inter_compl_iff (H A : Finset Ω) (hH : Odd H.card) :
    Odd (H ∩ Aᶜ).card ↔ ¬ Odd (H ∩ A).card := by
  have E := chi_compl_all H A
  simp only [chi, Finset.inter_univ, if_pos hH] at E
  by_cases h : Odd (H ∩ A).card <;> by_cases g : Odd (H ∩ Aᶜ).card <;> norm_num [h,g] at E ⊢

theorem walsh_eq_total_sub (z : Finset Ω → ℝ) (H : Finset Ω) :
    walsh z H = (∑ A, z A) - 2 * reading z H := by
  simp only [walsh, reading, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A _
  unfold chi
  split_ifs <;> ring

theorem full_orthogonality (A B : Finset Ω) :
    (∑ H, chi H A * chi H B) = if A = B then (2 : ℝ)^Fintype.card Ω else 0 := by
  simp_rw [chi_coords]
  rw [Equiv.sum_comp (coords (Ω := Ω)) (fun H => TIR2.Walsh.chi H (coords A) * TIR2.Walsh.chi H (coords B))]
  rw [TIR2.Walsh.orthogonality, TIR2.Walsh.card_G, Nat.cast_pow, Nat.cast_ofNat]
  simp [Equiv.apply_eq_iff_eq]

theorem full_inversion (z : Finset Ω → ℝ) (A : Finset Ω) :
    (∑ H, walsh z H * chi H A) = ((2 : ℝ)^Fintype.card Ω) * z A := by
  simp only [walsh, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, full_orthogonality, mul_ite, mul_zero]
  simp [mul_comm]

theorem walsh_injective : Function.Injective (walsh (Ω := Ω)) := by
  intro z z' h
  funext A
  have E := full_inversion z A
  rw [h, full_inversion] at E
  exact (mul_left_cancel₀ (by positivity) E).symm

theorem odd_orthogonality (A B : Finset Ω) :
    (∑ H, if Odd H.card then chi H A * chi H B else 0) =
      ((2 : ℝ)^Fintype.card Ω / 2) *
        ((if A = B then 1 else 0) - (if A = Bᶜ then 1 else 0)) := by
  have h (H : Finset Ω) :
    (if Odd H.card then chi H A * chi H B else 0) =
      (chi H A * chi H B - chi H A * chi H Bᶜ) / 2 := by
    rw [chi_compl_all]
    by_cases hH : Odd H.card
    · have hU : chi H (Finset.univ : Finset Ω) = -1 := by simp [chi, hH]
      rw [hU, if_pos hH]
      ring
    · have hU : chi H (Finset.univ : Finset Ω) = 1 := by simp [chi, hH]
      rw [hU, if_neg hH]
      ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib, full_orthogonality]
  split_ifs <;> ring

theorem odd_inversion (z : Finset Ω → ℝ) (A : Finset Ω) :
    (∑ H, if Odd H.card then walsh z H * chi H A else 0) =
      ((2 : ℝ)^Fintype.card Ω / 2) * antisym z A := by
  have h (H : Finset Ω) :
      (if Odd H.card then walsh z H * chi H A else 0) =
        ∑ B, z B * (if Odd H.card then chi H A * chi H B else 0) := by
    unfold walsh
    split_ifs with h
    · simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro B _
      ring
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, odd_orthogonality]
  simp only [mul_left_comm _ ((2 : ℝ)^Fintype.card Ω / 2), ← Finset.mul_sum]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    show ∀ B : Finset Ω, A = Bᶜ ↔ B = Aᶜ from fun B => by
      constructor
      · intro hh; rw [hh, compl_compl]
      · intro hh; rw [hh, compl_compl],
    eq_comm (a := A)]
  simp [antisym]

omit [DecidableEq Ω] in
theorem half_power [Nonempty Ω] :
    ((2 : ℝ)^Fintype.card Ω) / 2 = (2 : ℝ)^(Fintype.card Ω - 1) := by
  have E : Fintype.card Ω - 1 + 1 = Fintype.card Ω := by
    have := Fintype.card_pos (α := Ω)
    omega
  calc
    _ = ((2 : ℝ)^(Fintype.card Ω - 1 + 1)) / 2 := by rw [E]
    _ = _ := by rw [pow_succ]; ring

/-- Antisymmetric masses are recovered from the observed total and odd readings. -/
theorem recover_from_odd_readings [Nonempty Ω] (z : Finset Ω → ℝ) (A : Finset Ω) :
    (∑ H, if Odd H.card then ((∑ B, z B) - 2 * reading z H) * chi H A else 0) /
      (2 : ℝ)^(Fintype.card Ω - 1) = antisym z A := by
  simp_rw [← walsh_eq_total_sub]
  rw [odd_inversion, half_power]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem antisym_eq_of_readings (z z' : Finset Ω → ℝ)
    (htotal : (∑ A, z A) = ∑ A, z' A)
    (hread : ∀ H, Odd H.card → reading z H = reading z' H) :
    antisym z = antisym z' := by
  funext A
  have h (H : Finset Ω) :
      (if Odd H.card then walsh z H * chi H A else 0) =
        (if Odd H.card then walsh z' H * chi H A else 0) := by
    split_ifs with hH
    · rw [walsh_eq_total_sub, walsh_eq_total_sub, htotal, hread H hH]
    · rfl
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset (Finset Ω)) = Finset.univ) (fun H _ => h H)
  rw [odd_inversion, odd_inversion] at eq
  exact mul_left_cancel₀ (by positivity) eq

end
end CP05Walsh
