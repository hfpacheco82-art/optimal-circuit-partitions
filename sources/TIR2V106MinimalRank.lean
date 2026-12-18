import TIR2V106Data
import Mathlib.Tactic
import Mathlib.Data.List.Sublists
import Mathlib.Data.Matrix.Mul

open scoped BigOperators
namespace TIR2V106MinimalRank
open TIR2V106Data

def supportColumns (c : Nat) : List Nat :=
    (range16.filter fun i => bit c i == 1).map fun i => opened[i]!

def minimalCheck (c : Nat) (l : List Nat) : Bool :=
    (l == []) || (l == supportColumns c) || !(xorSum l == 0)

theorem all_proper_checks :
    masks.all (fun c => (supportColumns c).sublists.all (minimalCheck c)) = true := by decide

theorem proper_subset_not_relation (c : Nat) (hc : c ∈ masks) (l : List Nat)
    (hl : l.Sublist (supportColumns c)) (h₀ : l ≠ []) (h₁ : l ≠ supportColumns c) :
    xorSum l ≠ 0 := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp all_proper_checks c hc) l
    (List.mem_sublists.mpr hl)
  simpa [minimalCheck,h₀,h₁] using H

theorem all_nonempty : masks.all (fun c => !(supportColumns c == [])) = true := by decide

theorem listed_relations_are_minimal (c : Nat) (hc : c ∈ masks) :
    supportColumns c ≠ [] ∧ xorSum (supportColumns c)=0 ∧
      ∀ l : List Nat, l.Sublist (supportColumns c) →
        l ≠ [] → l ≠ supportColumns c → xorSum l ≠ 0 := by
  refine ⟨?_,?_,fun l hl h0 h1 => proper_subset_not_relation c hc l hl h0 h1⟩
  · simpa using List.all_eq_true.mp all_nonempty c hc
  · simpa [supportColumns] using List.all_eq_true.mp opened_relations c hc

theorem range_sum_list {R : Type*} [AddCommMonoid R] (f : Nat → R) (n : Nat) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]

theorem left_inverse_entry_Z (i j : Fin 15) :
  (∑ l : Fin 15, (K[i.val]!)[l.val]! * A l.val j.val) =
      if i=j then 48 else 0 := by
  have hi : i.val ∈ range15 := by simpa [range15] using i.isLt
  have hj : j.val ∈ range15 := by simpa [range15] using j.isLt
  have hh := List.all_eq_true.mp (List.all_eq_true.mp scaled_left_inverse i.val hi) j.val hj
  rw [Fin.sum_univ_eq_sum_range (fun l : Nat => (K[i.val]!)[l]! * A l j.val) 15,range_sum_list]
  simpa [range15,Fin.ext_iff] using hh

def tight : Matrix (Fin 15) (Fin 15) ℝ := fun i j => A i.val j.val
def left : Matrix (Fin 15) (Fin 15) ℝ := fun i l => (K[i.val]!)[l.val]!

theorem left_inverse_matrix : left*tight = (48 : ℝ) • 1 := by
  ext i j
  simp only [Matrix.mul_apply, left, tight, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact_mod_cast left_inverse_entry_Z i j

theorem tight_weights_unique {u v : Fin 15 → ℝ} (h : tight.mulVec u = tight.mulVec v) :
    u = v := by
  have z := congrArg (left.mulVec) h
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,left_inverse_matrix] at z
  funext i
  have zi := congrFun z i
  simpa [Matrix.smul_mulVec_assoc] using zi

end TIR2V106MinimalRank
#print axioms TIR2V106MinimalRank.listed_relations_are_minimal
#print axioms TIR2V106MinimalRank.left_inverse_matrix
#print axioms TIR2V106MinimalRank.tight_weights_unique

namespace TIR2V106MinimalRank

/-- Neither endpoint of a positive convex decomposition can use a zero
    coordinate of the middle point when the endpoints are nonnegative. -/
theorem zero_coordinate_inherited {I : Type*} (x y z : I → ℝ) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hm : ∀ i, z i = t*x i+(1-t)*y i) (i : I) (hz : z i=0) :
    x i=0 ∧ y i=0 := by
  have ha := mul_nonneg ht.le (hx i)
  have hb := mul_nonneg (sub_nonneg.mpr ht'.le) (hy i)
  have hc := hm i
  rw [hz] at hc
  have h1 : t*x i=0 := by linarith
  have h2 : (1-t)*y i=0 := by linarith
  exact ⟨(mul_eq_zero.mp h1).resolve_left ht.ne',
    (mul_eq_zero.mp h2).resolve_left (sub_pos.mpr ht').ne'⟩

/-- The selected tight rows force rigidity in any convex decomposition
    after restricting to the original support. -/
theorem tight_extreme_support (u v z b : Fin 15 → ℝ) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (hu : ∀ i, b i ≤ (tight.mulVec u) i)
    (hv : ∀ i, b i ≤ (tight.mulVec v) i)
    (hz : tight.mulVec z = b)
    (hc : z = t • u + (1-t) • v) :
    u = z ∧ v = z := by
  have hs : ∀ i, b i = t*(tight.mulVec u) i+(1-t)*(tight.mulVec v) i := by
    intro i
    have hh := congrFun (congrArg (tight.mulVec) hc) i
    simpa [hz, Matrix.mulVec_add,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] using hh
  have hends (i : Fin 15) : (tight.mulVec u) i = b i ∧ (tight.mulVec v) i = b i := by
    have a := mul_nonneg ht.le (sub_nonneg.mpr (hu i))
    have b' := mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr (hv i))
    have H := hs i
    have h1 : t*((tight.mulVec u) i-b i)=0 := by nlinarith
    have h2 : (1-t)*((tight.mulVec v) i-b i)=0 := by nlinarith
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ht.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (sub_pos.mpr ht').ne')⟩
  exact ⟨tight_weights_unique ((funext fun i => (hends i).1).trans hz.symm),
    tight_weights_unique ((funext fun i => (hends i).2).trans hz.symm)⟩
end TIR2V106MinimalRank
#print axioms TIR2V106MinimalRank.zero_coordinate_inherited
#print axioms TIR2V106MinimalRank.tight_extreme_support
