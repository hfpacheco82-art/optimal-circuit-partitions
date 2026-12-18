import M05V70Rigidity
import M05V70Rows
import Mathlib.Data.Real.Basic
open scoped BigOperators
namespace TIR2.Amigo05.V70.RealLP
open TIR2.Amigo05.V70
noncomputable section

def pointStar (r : ℝ) : ℝ := 1/4-r/2
def oddMult (r : ℝ) : ℝ := 1/12-r/2
def localPrice (r : ℝ) (m : Mask) : ℝ :=
  (k m:ℝ)/3 + pointStar r * (s m:ℝ) - oddMult r * (t m:ℝ)

theorem local_dual_rhs (r : ℝ) : 1 + pointStar r - 3 * oddMult r = 1+r := by
  unfold pointStar oddMult
  ring

theorem odd_mult_nonnegative (r : ℝ) (hr : r ≤ 1/6) : 0 ≤ oddMult r := by
  unfold oddMult
  linarith

theorem odd_mult_positive (r : ℝ) (hr : r < 1/6) : 0 < oddMult r := by
  unfold oddMult
  linarith

variable {V C : Type*} [Fintype V] [Fintype C]
variable (m : C → V → Mask) (z : C → ℝ) (r : V → ℝ)

def columnPrice (c : C) : ℝ := ∑ v, localPrice (r v) (m c v)
def parityMass (v : V) : ℝ := ∑ c, z c * (t (m c v):ℝ)
def exposure (c : C) : ℝ := ∑ v, (3 * (s (m c v):ℝ) - (t (m c v):ℝ))

theorem dual_identity
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℝ)) = 3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℝ)) = 1) :
    (Fintype.card V:ℝ) + (∑ v, r v) - ∑ c, z c =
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
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℝ)) = 3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℝ)) = 1)
    (hpar : ∀ v, 3 ≤ parityMass m z v)
    (hcol : ∀ c, 1 ≤ columnPrice m r c) :
    (∑ c, z c) ≤ (Fintype.card V:ℝ) + ∑ v, r v := by
  have h := dual_identity m z r hk hs
  have h₁ : 0 ≤ ∑ v, oddMult (r v) * (parityMass m z v - 3) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (odd_mult_nonnegative _ (hr v)) (by linarith [hpar v])
  have h₂ : 0 ≤ ∑ c, z c * (columnPrice m r c - 1) :=
    Finset.sum_nonneg fun c _ => mul_nonneg (hz c) (by linarith [hcol c])
  linarith

theorem tight_and_saturated
    (hz : ∀ c, 0 ≤ z c) (hr : ∀ v, r v < 1/6)
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℝ)) = 3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℝ)) = 1)
    (hpar : ∀ v, 3 ≤ parityMass m z v)
    (hcol : ∀ c, 1 ≤ columnPrice m r c)
    (he : (∑ c, z c) = (Fintype.card V:ℝ) + ∑ v, r v) :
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
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℝ)) = 1)
    (hp : ∀ v, parityMass m z v = 3) : (∑ c, z c * exposure m c) = 0 := by
  unfold exposure
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (z _) 3, ← Finset.mul_sum]
  change 3 * (∑ c, z c * (s (m c v):ℝ)) - parityMass m z v = _
  rw [hs v,hp v]
  ring

theorem exposure_excludes
    (hz : ∀ c, 0 ≤ z c)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℝ)) = 1)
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

theorem rational_to_real (q : V → ℚ) (c : C) :
    columnPrice m (fun v => (q v : ℝ)) c = (V70.columnPrice m q c : ℝ) := by
  unfold columnPrice V70.columnPrice
  push_cast
  apply Finset.sum_congr rfl
  intro v hv
  unfold localPrice V70.localPrice pointStar V70.pointStar oddMult V70.oddMult
  push_cast
  ring

theorem real_flag_mass_of_odd_rows [DecidableEq V]
    (ho : ∀ H : Finset (V × Fin 4), Odd H.card →
      1 ≤ ∑ c, z c * (if Odd (H ∩ pointColumn m c).card then 1 else 0))
    (v : V) : 3 ≤ parityMass m z v := by
  have H (j : Fin 3) : (1:ℝ) ≤ ∑ c, z c * ((flagAt (m c v) j).toNat:ℝ) := by
    have hh := ho (starCornerRow v j) (starCornerRow_odd v j)
    simp only [column_row_intersect m, row_flag] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro c hc
    cases h : flagAt (m c v) j <;> simp [h]
  have HS := Finset.sum_le_sum (s := Finset.univ) (fun j _ => H j)
  unfold parityMass
  simp_rw [row_count]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  norm_num at HS
  exact HS

open TIR2.V57.Geometry

/-- LP over real masses, with a rational budget witness. No missing geometry
premise for the column bound: each actual mask column is a minimal relation. -/
theorem real_global_upper {E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Network V E} (L : Labelling G) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c))
    (hz : ∀ c, 0 ≤ z c) (hr : ∀ v, 0 ≤ q v ∧ q v ≤ 1/6) (hb : geomBudget G q)
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℝ)) = 3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℝ)) = 1)
    (ho : ∀ H : Finset (V × Fin 4), Odd H.card →
      1 ≤ ∑ c, z c * (if Odd (H ∩ pointColumn m c).card then 1 else 0)) :
    (∑ c, z c) ≤ (Fintype.card V:ℝ) + ∑ v, (q v:ℝ) := by
  apply dual_value_upper m z (fun v => (q v:ℝ)) hz _ hk hs
    (real_flag_mass_of_odd_rows m z ho)
  · intro c
    rw [rational_to_real]
    have H := min_column_price L q (fun v => (hr v).1) hb (m c) (hmin c)
    exact_mod_cast H
  · intro v
    change (q v:ℝ) ≤ (1:ℝ)/6
    have hh : (q v:ℝ) ≤ (((1:ℚ)/6:ℚ):ℝ) := Rat.cast_le.mpr (hr v).2
    norm_num at hh
    exact hh

end
end TIR2.Amigo05.V70.RealLP
