import Mathlib.Tactic

namespace TIR3.PaletteAccumulation

open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def prefixSet (key : V → ℕ) (n : ℕ) : Finset V :=
  univ.filter fun v => key v < n

def seen (key : V → ℕ) (pal : V → Finset C) (n : ℕ) : Finset C :=
  (prefixSet key n).biUnion pal

/-- An injective enumeration by natural keys allows gaps. A budget for
each palette's increment yields a global cardinality bound. -/
theorem accumulated_card_le_sum (key : V → ℕ) (hk : Function.Injective key)
    (pal : V → Finset C) (cost : V → ℕ)
    (step : ∀ v, ((seen key pal (key v)) ∪ pal v).card ≤
      (seen key pal (key v)).card + cost v) :
    ((univ : Finset V).biUnion pal).card ≤ ∑ v, cost v := by
  classical
  have hp (n : ℕ) : (seen key pal n).card ≤ ∑ v ∈ prefixSet key n, cost v := by
    induction n with
    | zero => simp [seen, prefixSet]
    | succ n ih =>
      by_cases he : ∃ v, key v = n
      · obtain ⟨v,hv⟩ := he
        have hpre : prefixSet key (n + 1) = insert v (prefixSet key n) := by
          ext u
          simp only [prefixSet, mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro hu
            by_cases h : key u = n
            · exact Or.inl (hk (h.trans hv.symm))
            · exact Or.inr (by omega)
          · rintro (rfl | hu)
            · omega
            · omega
        have hn : v ∉ prefixSet key n := by simp [prefixSet, hv]
        have hstep := step v
        rw [hv] at hstep
        rw [show seen key pal (n + 1) =
            seen key pal n ∪ pal v by simp [seen, hpre, union_comm], hpre, sum_insert hn]
        omega
      · have hpre : prefixSet key (n + 1) = prefixSet key n := by
          ext u
          have hne : key u ≠ n := fun h => he ⟨u,h⟩
          simp only [prefixSet, mem_filter, mem_univ, true_and]
          omega
        simpa [seen, hpre, Nat.succ_eq_add_one] using ih
  let bound := ∑ x, key x
  have hall : prefixSet key (bound + 1) = univ := by
    ext v
    have hh : key v ≤ bound :=
      single_le_sum (fun x _ => Nat.zero_le (key x)) (mem_univ v)
    simp [prefixSet, Nat.lt_succ_of_le hh]
  simpa [seen, hall] using hp (bound + 1)

end TIR3.PaletteAccumulation

#print axioms TIR3.PaletteAccumulation.accumulated_card_le_sum
