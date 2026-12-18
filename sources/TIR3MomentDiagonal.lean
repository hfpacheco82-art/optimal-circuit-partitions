import CP05Walsh
import Mathlib.Tactic

open scoped BigOperators
open TIR2.Walsh
namespace TIR3.MetricMoments
noncomputable section
set_option maxHeartbeats 1200000

variable {m : ℕ}

def hamming (x : G m) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

def moment (p : G m → ℝ) (k : ℕ) (b : G m) : ℝ :=
  ∑ x, p x * (hamming (x+b) : ℝ)^k

def shiftK (p K : G m → ℝ) (b : G m) : ℝ :=
  ∑ x, p x * K (x+b)

theorem diagonal (p K : G m → ℝ) (a : G m) :
    hat (shiftK p K) a = hat p a * hat K a := by
  classical
  unfold hat shiftK
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  let e : G m ≃ G m :=
    { toFun := fun y => x + y, invFun := fun y => x + y
      left_inv := fun y => by change x + (x+y) = y; rw [← add_assoc, TIR2.Walsh.add_self_eq_zero, zero_add]
      right_inv := fun y => by change x + (x+y) = y; rw [← add_assoc, TIR2.Walsh.add_self_eq_zero, zero_add] }
  rw [← e.sum_comp (fun b => p x * K (x+b) * chi a b)]
  apply Finset.sum_congr rfl
  intro y _
  change p x * K (x+(x+y)) * chi a (x+y) = p x * chi a x * (K y * chi a y)
  rw [← add_assoc x x y, TIR2.Walsh.add_self_eq_zero, zero_add, chi_add]
  ring

theorem moment_diagonal (p : G m → ℝ) (k : ℕ) (a : G m) :
    hat (moment p k) a = hat p a * hat (fun x => (hamming x : ℝ)^k) a :=
  by
    change hat (shiftK p (fun x => (hamming x : ℝ)^k)) a = _
    exact diagonal p (fun x => (hamming x : ℝ)^k) a

#print axioms diagonal
#print axioms moment_diagonal
end
end TIR3.MetricMoments
