import TIR2V106MinimalRank
import TIR2V106OddRows
open scoped BigOperators
namespace TIR2V106Witness
open TIR2V106Data TIR2V106MinimalRank TIR2V106OddRows

noncomputable def zStar : Fin 15 → ℝ := fun _ => 1/3

theorem coverage_row_count (i : Fin 16) :
    (∑ j : Fin 15, bit (masks[j.val]!) i.val) = 3 := by
  have hi : i.val ∈ range16 := by simpa [range16] using i.isLt
  have hh := List.all_eq_true.mp exact_triple_coverage i.val hi
  rw [Fin.sum_univ_eq_sum_range (fun j : Nat => bit (masks[j]!) i.val) 15,range_sum_list]
  simpa [range15] using hh

theorem coverage (i : Fin 16) :
    ∑ j : Fin 15, (bit (masks[j.val]!) i.val : ℝ) * zStar j = 1 := by
  have hh : (∑ j : Fin 15, (bit (masks[j.val]!) i.val : ℝ)) = 3 := by
    exact_mod_cast coverage_row_count i
  simp only [zStar, ← Finset.sum_mul,hh]
  norm_num

theorem odd_feasible (H : Fin 16 → F₂) (h : ∑ i, H i = 1) :
    1 ≤ ∑ j ∈ active H, zStar j := by
  have hn := odd_rows_satisfied H h
  have hR : (3:ℝ) ≤ ((active H).card : ℝ) := by exact_mod_cast hn
  simp [zStar]
  linarith

theorem terminals :
    (∑ j : Fin 15, if flags (masks[j.val]!) = (1,0) then zStar j else 0) = 1 ∧
    (∑ j : Fin 15, if flags (masks[j.val]!) = (0,1) then zStar j else 0) = 1 ∧
    (∑ j : Fin 15, if flags (masks[j.val]!) = (1,1) then zStar j else 0) = 0 := by
  have h0 : (∑ j : Fin 15, if flags (masks[j.val]!) = (1,0) then (1:ℕ) else 0) = 3 := by decide
  have h1 : (∑ j : Fin 15, if flags (masks[j.val]!) = (0,1) then (1:ℕ) else 0) = 3 := by decide
  have h2 : (∑ j : Fin 15, if flags (masks[j.val]!) = (1,1) then (1:ℕ) else 0) = 0 := by decide
  have f (x : Nat × Nat) (k : ℕ)
      (hh : (∑ j : Fin 15, if flags (masks[j.val]!) = x then (1:ℕ) else 0) = k) :
      (∑ j : Fin 15, if flags (masks[j.val]!) = x then zStar j else 0) = (k:ℝ)/3 := by
    have hR : (∑ j : Fin 15, if flags (masks[j.val]!) = x then (1:ℝ) else 0) = k := by
      exact_mod_cast hh
    simpa [zStar,Finset.sum_ite,div_eq_mul_inv] using
      congrArg (fun r : ℝ => r*(1/3)) hR
  refine ⟨?_,?_,?_⟩
  · convert f (1,0) 3 h0 using 1 <;> norm_num
  · convert f (0,1) 3 h1 using 1 <;> norm_num
  · convert f (1,1) 0 h2 using 1 <;> norm_num

theorem objective : ∑ j, zStar j = 5 := by
  norm_num [zStar]

theorem tight_at_zStar : tight.mulVec zStar = fun _ => 1 := by
  funext i
  have hi : i.val ∈ range15 := by simpa [range15] using i.isLt
  have hZ : (∑ j : Fin 15, A i.val j.val) = 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : Nat => A i.val j) 15,range_sum_list]
    simpa [range15] using List.all_eq_true.mp rows_tight i.val hi
  have hR : (∑ j : Fin 15, (A i.val j.val : ℝ)) = 3 := by exact_mod_cast hZ
  change (∑ j : Fin 15, (A i.val j.val : ℝ) * (1/3)) = 1
  rw [← Finset.sum_mul,hR]
  norm_num

end TIR2V106Witness
#print axioms TIR2V106Witness.coverage
#print axioms TIR2V106Witness.odd_feasible
#print axioms TIR2V106Witness.terminals
#print axioms TIR2V106Witness.objective
#print axioms TIR2V106Witness.tight_at_zStar
