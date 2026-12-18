import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace TIR3.Support

noncomputable section

variable {B : Type*} [Fintype B] [DecidableEq B] {W : B → Type*}
variable (P : ∀ b, Set (W b)) (value : ∀ b, W b → ℝ)

def MaximalIn {X : Type*} (P : Set X) (v : X → ℝ) (x : X) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, v y ≤ v x

/-- On a product with additive objective, the optimal face is the product
of the local optimal faces, including infeasible products. -/
theorem optimal_product (x : ∀ b, W b) :
    MaximalIn (Set.pi Set.univ P) (fun y => ∑ b, value b (y b)) x ↔
      ∀ b, MaximalIn (P b) (value b) (x b) := by
  constructor
  · rintro ⟨hx,hmax⟩ b
    refine ⟨hx b (Set.mem_univ _),fun u hu => ?_⟩
    let y := Function.update x b u
    have mem : y ∈ Set.pi Set.univ P := by
      intro c _
      by_cases h : c = b
      · subst c
        simpa [y] using hu
      · simpa [y,Function.update_of_ne h] using hx c (Set.mem_univ _)
    have H : (∑ c, value c (y c)) ≤ ∑ c, value c (x c) := hmax y mem
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ b)] at H
    have eq :
        ∑ c ∈ Finset.univ.erase b, value c (y c) =
          ∑ c ∈ Finset.univ.erase b, value c (x c) := by
      apply Finset.sum_congr rfl
      intro c hc
      simp [y, Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [eq,show y b = u by simp [y]] at H
    linarith
  · intro h
    exact ⟨fun b _ => (h b).1,fun y hy => sum_le_sum fun b _ => (h b).2 _ (hy b (Set.mem_univ _))⟩

theorem extreme_product [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)] :
    Set.extremePoints ℝ (Set.pi Set.univ P) =
      Set.pi Set.univ (fun b => Set.extremePoints ℝ (P b)) := extremePoints_pi P

/-- Denominators of a tuple are exactly the lcm of the coordinate denominators. -/
def commonDen (x : B → ℚ) : ℕ := univ.lcm (fun b => (x b).den)

theorem commonDen_spec (x : B → ℚ) (d : ℕ) :
    commonDen x ∣ d ↔ ∀ b, (x b).den ∣ d := by
  classical
  simpa [commonDen] using (Finset.lcm_dvd_iff (s := (univ : Finset B))
    (f := fun b => (x b).den) (a := d))

theorem denominator_divides_int_bound (a d : ℤ) : (Rat.divInt a d).den ∣ d.natAbs := by
  obtain ⟨k,h⟩ := Rat.den_dvd a d
  refine ⟨k.natAbs, ?_⟩
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs h

#print axioms optimal_product
#print axioms extreme_product
#print axioms commonDen_spec
#print axioms denominator_divides_int_bound

end
end TIR3.Support
