import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic

open scoped BigOperators
namespace TIR3.Denominator

variable {I J : Type*} [Fintype J]
variable (a : J → ((I → ℝ) →ₗ[ℝ] ℝ)) (b : J → ℝ) (eq : J → Prop)

def feasible : Set (I → ℝ) :=
  {z | ∀ j, b j ≤ a j z ∧ (eq j → a j z = b j)}

theorem active_kernel_zero {z d : I → ℝ}
    (hz : z ∈ (feasible a b eq).extremePoints ℝ)
    (hd : ∀ j, a j z = b j → a j d = 0) : d = 0 := by
  classical
  let slack : J → ℝ := fun j => if a j z = b j then 1 else
    (a j z - b j) / (|a j d| + 1)
  have hp (j) : 0 < slack j := by
    dsimp [slack]
    split
    · norm_num
    · rename_i h
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hz.1 j).1 (Ne.symm h))) (by positivity)
  let M := 1 + ∑ j, (slack j)⁻¹
  let t := M⁻¹
  have hMn : 0 < M := by
    have hs : 0 ≤ ∑ j, (slack j)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (hp i)).le
    dsimp [M]
    linarith
  have ht : 0 < t := inv_pos.mpr hMn
  have hle (j : J) : t ≤ slack j := by
    have H : (slack j)⁻¹ ≤ ∑ k, (slack k)⁻¹ :=
      Finset.single_le_sum (fun i _ => (inv_pos.mpr (hp i)).le) (Finset.mem_univ j)
    have HS : (slack j)⁻¹ ≤ M := by dsimp [M]; linarith
    simpa [t] using (inv_anti₀ (inv_pos.mpr (hp j)) HS)
  have bound (j : J) : t * |a j d| ≤ a j z - b j := by
    by_cases h : a j z = b j
    · simp [h, hd j h]
    · have hh : t ≤ (a j z - b j) / (|a j d| + 1) := by simpa [slack,h] using hle j
      have hh' := (le_div_iff₀ (show 0 < |a j d|+1 by positivity)).mp hh
      linarith
  let u := z + t • d
  let v := z - t • d
  have hu : u ∈ feasible a b eq := by
    intro j
    change b j ≤ a j u ∧ (eq j → a j u = b j)
    simp only [u, map_add, map_smul, smul_eq_mul]
    constructor
    · have H := mul_le_mul_of_nonneg_left (neg_abs_le (a j d)) ht.le
      linarith [bound j]
    · intro he
      have H := (hz.1 j).2 he
      simp [H, hd j H]
  have hv : v ∈ feasible a b eq := by
    intro j
    change b j ≤ a j v ∧ (eq j → a j v = b j)
    simp only [v, map_sub, map_smul, smul_eq_mul]
    constructor
    · have H := mul_le_mul_of_nonneg_left (le_abs_self (a j d)) ht.le
      linarith [bound j]
    · intro he
      have H := (hz.1 j).2 he
      simp [H, hd j H]
  have hm : z ∈ openSegment ℝ u v := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    change (1/2:ℝ) * (z i+t*d i) + (1/2:ℝ) * (z i-t*d i) = z i
    ring
  have huz := hz.2 hu hv hm |>.1
  ext i
  have hi := congrFun huz i
  change z i + t*d i = z i at hi
  exact (mul_eq_zero.mp (by linarith : t*d i = 0)).resolve_left ht.ne'

#print axioms active_kernel_zero
end TIR3.Denominator
