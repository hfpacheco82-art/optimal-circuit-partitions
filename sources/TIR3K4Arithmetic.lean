import TIR2V106Witness

open scoped BigOperators

namespace TIR3.K4Arithmetic
open TIR2V106Data TIR2V106MinimalRank TIR2V106Witness

/-- All six local edge-activation masks of the printed K4 witness.
Edges are 01,02,03,12,13,23 and the incidence is taken at the first endpoint. -/
def leftIncidences : Fin 6 → Nat := ![14, 13, 11, 208, 176, 2816]

theorem active_counts : ∀ i : Fin 6,
    (∑ j : Fin 15, if parity (leftIncidences i) (masks[j.val]!) = 1 then (1 : ℕ) else 0) = 3 := by decide

theorem active_masses (i : Fin 6) :
    (∑ j : Fin 15, if parity (leftIncidences i) (masks[j.val]!) = 1 then zStar j else 0) = 1 := by
  have count : (∑ j : Fin 15, if parity (leftIncidences i) (masks[j.val]!) = 1
      then (1 : ℝ) else 0) = 3 := by
    exact_mod_cast active_counts i
  calc
    _ = ∑ j : Fin 15, (if parity (leftIncidences i) (masks[j.val]!) = 1 then (1 : ℝ) else 0) * (1/3) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp [zStar]
    _ = 1 := by rw [← Finset.sum_mul, count]; norm_num

theorem unique_if_tight (u v : Fin 15 → ℝ) (a : ℝ)
    (ha : 0 < a) (ha' : a < 1)
    (hu : ∀ i, 1 ≤ (tight.mulVec u) i) (hv : ∀ i, 1 ≤ (tight.mulVec v) i)
    (h : zStar = a • u + (1-a) • v) :
    u = zStar ∧ v = zStar :=
  tight_extreme_support u v zStar (fun _ => 1) a ha ha' hu hv tight_at_zStar h

#print axioms active_counts
#print axioms active_masses
#print axioms unique_if_tight
end TIR3.K4Arithmetic
