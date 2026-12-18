import M05V70Local
open scoped BigOperators
namespace TIR2.Amigo05.V70

variable {V C : Type*} [Fintype V] [Fintype C]
variable (m : C → V → Mask) (z : C → ℚ) (r : V → ℚ)

def columnPrice (c : C) : ℚ := ∑ v, localPrice (r v) (m c v)
def parityMass (v : V) : ℚ := ∑ c, z c * (t (m c v):ℚ)
def exposure (c : C) : ℚ := ∑ v, (3 * (s (m c v):ℚ) - (t (m c v):ℚ))

theorem dual_identity
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℚ)) = 3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℚ)) = 1) :
    (Fintype.card V:ℚ) + (∑ v, r v) - ∑ c, z c =
      (∑ v, oddMult (r v) * (parityMass m z v - 3)) +
      ∑ c, z c * (columnPrice m r c - 1) := by
  have H (v : V) : (∑ c, z c * localPrice (r v) (m c v)) =
      1 + pointStar (r v) - oddMult (r v) * parityMass m z v := by
    unfold localPrice parityMass
    simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp_rw [mul_left_comm (z _) (pointStar (r v)),
      mul_left_comm (z _) (oddMult (r v))]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hk v, hs v]
    ring
  have hC : ∑ c, z c * (columnPrice m r c - 1) =
      (∑ v, (1 + pointStar (r v) - oddMult (r v) * parityMass m z v)) - ∑ c, z c := by
    simp only [columnPrice,mul_sub,mul_one,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [H,Finset.sum_sub_distrib]
  rw [hC]
  have J (v : V) : oddMult (r v) * (parityMass m z v - 3) +
      (1 + pointStar (r v) - oddMult (r v) * parityMass m z v) = 1 + r v := by
    linarith [local_dual_rhs (r v)]
  rw [← add_sub_assoc,← Finset.sum_add_distrib]
  simp_rw [J,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ]

theorem dual_value_upper
    (hz : ∀ c, 0 ≤ z c) (hr : ∀ v, r v ≤ 1/6)
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℚ)) = 3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℚ)) = 1)
    (hpar : ∀ v, 3 ≤ parityMass m z v)
    (hcol : ∀ c, 1 ≤ columnPrice m r c) :
    (∑ c, z c) ≤ (Fintype.card V:ℚ) + ∑ v, r v := by
  have h := dual_identity m z r hk hs
  have h₁ : 0 ≤ ∑ v, oddMult (r v) * (parityMass m z v - 3) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (odd_mult_nonnegative _ (hr v)) (by linarith [hpar v])
  have h₂ : 0 ≤ ∑ c, z c * (columnPrice m r c - 1) :=
    Finset.sum_nonneg fun c _ => mul_nonneg (hz c) (by linarith [hcol c])
  linarith

theorem tight_and_saturated
    (hz : ∀ c, 0 ≤ z c) (hr : ∀ v, r v < 1/6)
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℚ)) = 3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℚ)) = 1)
    (hpar : ∀ v, 3 ≤ parityMass m z v)
    (hcol : ∀ c, 1 ≤ columnPrice m r c)
    (he : (∑ c, z c) = (Fintype.card V:ℚ) + ∑ v, r v) :
    (∀ v, parityMass m z v = 3) ∧ (∀ c, 0 < z c → columnPrice m r c = 1) := by
  classical
  have h := dual_identity m z r hk hs
  have h₁ (v : V) : 0 ≤ oddMult (r v) * (parityMass m z v - 3) :=
    mul_nonneg (odd_mult_nonnegative _ (hr v).le) (by linarith [hpar v])
  have h₂ (c : C) : 0 ≤ z c * (columnPrice m r c - 1) :=
    mul_nonneg (hz c) (by linarith [hcol c])
  have S₁ := Finset.sum_nonneg (s := Finset.univ) (fun v _ => h₁ v)
  have S₂ := Finset.sum_nonneg (s := Finset.univ) (fun c _ => h₂ c)
  constructor
  · intro v
    have H := Finset.single_le_sum (f := fun v => oddMult (r v) * (parityMass m z v - 3))
      (s := Finset.univ) (fun v _ => h₁ v) (Finset.mem_univ v)
    dsimp at H
    have hZ : oddMult (r v) * (parityMass m z v - 3) = 0 := by linarith [h₁ v]
    rcases mul_eq_zero.mp hZ with ha|hb
    · exact ((odd_mult_positive _ (hr v)).ne' ha).elim
    · linarith
  · intro c hc
    have H := Finset.single_le_sum (f := fun c => z c * (columnPrice m r c - 1))
      (s := Finset.univ) (fun c _ => h₂ c) (Finset.mem_univ c)
    dsimp at H
    have hZ : z c * (columnPrice m r c - 1) = 0 := by linarith [h₂ c]
    rcases mul_eq_zero.mp hZ with ha|hb
    · exact (hc.ne' ha).elim
    · linarith

theorem exposure_zero
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℚ)) = 1)
    (hp : ∀ v, parityMass m z v = 3) : (∑ c, z c * exposure m c) = 0 := by
  unfold exposure
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (z _) 3, ← Finset.mul_sum]
  change 3 * (∑ c, z c * (s (m c v):ℚ)) - parityMass m z v = _
  rw [hs v,hp v]
  ring

theorem exposure_excludes
    (hz : ∀ c, 0 ≤ z c)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℚ)) = 1)
    (hp : ∀ v, parityMass m z v = 3)
    (hy : ∀ c, 0 < z c → 0 ≤ exposure m c)
    (c : C) (hpos : 0 < exposure m c) : z c = 0 := by
  classical
  have h₀ (a : C) (_ : a ∈ (Finset.univ : Finset C)) :
      0 ≤ z a * exposure m a := by
    by_cases h : 0 < z a
    · exact mul_nonneg (hz a) (hy a h)
    · have h' : z a = 0 := by linarith [hz a]
      simp [h']
  have hu := Finset.single_le_sum h₀ (Finset.mem_univ c)
  rw [exposure_zero m z hs hp] at hu
  by_contra hn
  exact (not_lt_of_ge hu) (mul_pos (lt_of_le_of_ne (hz c) (Ne.symm hn)) hpos)

end TIR2.Amigo05.V70
