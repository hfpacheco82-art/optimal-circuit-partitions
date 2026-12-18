




import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TIR2.V64Budget

open scoped BigOperators

theorem triangle_saturation (a b c : ℚ)
    (ha : a ≤ 1 / 6) (hb : b ≤ 1 / 6) (hc : c ≤ 1 / 6)
    (h : 1 / 2 ≤ a + b + c) :
    a = 1 / 6 ∧ b = 1 / 6 ∧ c = 1 / 6 := by
  constructor
  · linarith
  · constructor <;> linarith

theorem triangle_partition_saturation {m : ℕ} (r : Fin m → Fin 3 → ℚ)
    (cap : ∀ i j, r i j ≤ 1 / 6)
    (tri : ∀ i, 1 / 2 ≤ r i 0 + r i 1 + r i 2) :
    ∀ i j, r i j = 1 / 6 := by
  intro i j
  have h := triangle_saturation (r i 0) (r i 1) (r i 2)
    (cap i 0) (cap i 1) (cap i 2) (tri i)
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem truncated_tetrahedron_total (r : Fin 4 → Fin 3 → ℚ)
    (cap : ∀ i j, r i j ≤ 1 / 6)
    (tri : ∀ i, 1 / 2 ≤ r i 0 + r i 1 + r i 2) :
    (∑ i : Fin 4, ∑ j : Fin 3, r i j) = 2 := by
  have hr : r = fun _ _ => (1 : ℚ) / 6 := by
    funext i j
    exact triangle_partition_saturation r cap tri i j
  rw [hr]
  norm_num [Fin.sum_univ_succ]

theorem uniform_budget_ok (k c : ℕ) (h : 6 ≤ k + c) :
    (1 : ℚ) - (c : ℚ) / 6 ≤ (k : ℚ) / 6 := by
  have hq : (6 : ℚ) ≤ (k : ℚ) + (c : ℚ) := by exact_mod_cast h
  linarith

-- Only the algebraic part of the component-contraction theorem.
-- The equality of component counts must still be proved in the graph model.
theorem beta_component_bookkeeping (v eInt eExt cLocal cWhole : ℤ) :
    eInt + eExt - v + cWhole =
      (eInt - v + cLocal) + (eExt - cLocal + cWhole) := by ring

theorem beta_naive_gap (eExt blocks cLocal cFine cCoarse : ℤ) :
    (eExt - blocks + cCoarse) - (eExt - cLocal + cFine) =
      cLocal - blocks + cCoarse - cFine := by ring

end TIR2.V64Budget
