import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace TIR2.Amigo04.Triangle

/-- A point-partition with an odd number selected has a part with an odd number selected. -/
theorem partition_odd {P C : Type*} [Fintype P] [Fintype C] [DecidableEq C]
    (M : P → C) (selected : P → Bool)
    (h : (∑ p : P, if selected p then 1 else 0 : ℕ) % 2 = 1) :
    ∃ c : C, (∑ p : P, if selected p ∧ M p = c then 1 else 0 : ℕ) % 2 = 1 := by
  classical
  by_contra hn
  push_neg at hn
  let row : C → ℕ := fun c => ∑ p : P, if selected p ∧ M p = c then 1 else 0
  have H (c : C) : row c % 2 = 0 := by
    have hc : row c % 2 ≠ 1 := hn c
    omega
  have sumH : ∀ s : Finset C, (∑ c ∈ s, row c) % 2 = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hcs ih => rw [Finset.sum_insert hcs, Nat.add_mod, H, ih]
  have sumE : (∑ c, row c) = ∑ p : P, if selected p then 1 else 0 := by
    unfold row
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    change (∑ c : C, if selected p ∧ M p = c then (1:ℕ) else 0) = _
    by_cases hp : selected p
    · simp only [hp, true_and, if_true]
      rw [Finset.sum_eq_single (M p)]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    · simp [hp]
  have z := sumH Finset.univ
  rw [sumE,h] at z
  contradiction

end TIR2.Amigo04.Triangle
#print axioms TIR2.Amigo04.Triangle.partition_odd
