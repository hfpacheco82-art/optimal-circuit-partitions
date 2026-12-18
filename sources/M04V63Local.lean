import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TIR2.Amigo04.Triangle
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Exact elimination of the v63 common-tight degree system. Columns in ascending mask order. -/
theorem common_degree_unique (w : ℕ → ℝ)
    (hn : ∀ c, 0 ≤ w c)
    (h0 : w 7 + w 25 + w 1057 = 1)
    (h1 : w 7 + w 12298 = 1)
    (h2 : w 7 + w 396 = 1)
    (h3 : w 25 + w 396 + w 12298 + w 25368 = 1)
    (h4 : w 25 + w 25368 = 1)
    (h5 : w 224 + w 800 + w 1057 = 1)
    (h6 : w 224 + w 10560 = 1)
    (h7 : w 224 + w 396 = 1)
    (_h8 : w 396 + w 800 + w 10560 + w 25368 = 1)
    (_h9 : w 800 + w 25368 = 1)
    (h10 : w 1057 + w 7168 + w 25600 = 1)
    (h11 : w 7168 + w 10560 = 1)
    (_h12 : w 7168 + w 12298 = 1)
    (_h13 : w 10560 + w 12298 + w 25368 + w 25600 = 1)
    (_h14 : w 25368 + w 25600 = 1)
    : w 7 = 1 ∧ w 25 = 0 ∧ w 224 = 1 ∧ w 396 = 0 ∧ w 800 = 0 ∧ w 1057 = 0 ∧ w 7168 = 1 ∧ w 10560 = 0 ∧ w 12298 = 0 ∧ w 25368 = 1 ∧ w 25600 = 0 := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> linarith [hn 25, hn 396, hn 800, hn 1057, hn 10560, hn 12298, hn 25600]

/-- Equation for the whole interval interpolating the C and B endpoint certificates. -/
theorem interpolate (r L B A U : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/6)
    (hC : L + B/6 + A/2 ≤ 9/2 + U/3)
    (hB : L + B/3 + 2*A/3 ≤ 14/3 + 7*U/18) :
    L + (1/6+r)*B + (1/2+r)*A ≤ 9/2+r + (1/3+r/3)*U := by
  have a := mul_nonneg (show 0 ≤ 1-6*r by linarith) (sub_nonneg.mpr hC)
  have b := mul_nonneg (show 0 ≤ 6*r by positivity) (sub_nonneg.mpr hB)
  nlinarith only [a,b]

theorem interpolation_eq_forces_both (r D₁ D₂ : ℝ) (hr : 0 < r) (hr' : r < 1/6)
    (ha : 0 ≤ D₁) (hb : 0 ≤ D₂) (h : (1-6*r)*D₁ + 6*r*D₂ = 0) : D₁ = 0 ∧ D₂ = 0 := by
  have hr₁ : 0 < 1-6*r := by linarith
  have hr₂ : 0 < 6*r := by positivity
  have a := mul_nonneg hr₁.le ha
  have b := mul_nonneg hr₂.le hb
  have A : (1-6*r)*D₁ = 0 := by linarith
  have B : 6*r*D₂ = 0 := by linarith
  exact ⟨(mul_eq_zero.mp A).resolve_left hr₁.ne', (mul_eq_zero.mp B).resolve_left hr₂.ne'⟩

end TIR2.Amigo04.Triangle
#print axioms TIR2.Amigo04.Triangle.interpolate
#print axioms TIR2.Amigo04.Triangle.interpolation_eq_forces_both

#print axioms TIR2.Amigo04.Triangle.common_degree_unique
