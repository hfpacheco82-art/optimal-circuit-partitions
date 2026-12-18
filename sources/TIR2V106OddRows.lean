import TIR2V106Data
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
namespace TIR2V106OddRows
open TIR2V106Data
abbrev F₂ := ZMod 2
def B (i : Fin 16) (j : Fin 15) : F₂ := (bit (masks[j.val]!) i.val : ℕ)
def D (r : Fin 4) (j : Fin 15) : F₂ := (bit (dep[r.val]!) j.val : ℕ)
def trace (H : Fin 16 → F₂) (j : Fin 15) : F₂ := ∑ i, B i j * H i

set_option maxHeartbeats 0 in
theorem rows_odd (i : Fin 16) : ∑ j : Fin 15, B i j = 1 := by
  fin_cases i <;> decide +revert

set_option maxHeartbeats 0 in
theorem checks_zero (r : Fin 4) (i : Fin 16) :
    ∑ j : Fin 15, D r j * B i j = 0 := by
  fin_cases r <;> fin_cases i <;> decide +revert

theorem checks_cover (j : Fin 15) : ∃ r : Fin 4, D r j = 1 := by
  fin_cases j <;> first | exact ⟨0, by decide +revert⟩ | exact ⟨1, by decide +revert⟩ |
    exact ⟨2, by decide +revert⟩ | exact ⟨3, by decide +revert⟩

theorem trace_odd (H : Fin 16 → F₂) : ∑ j, trace H j = ∑ i, H i := by
  simp only [trace]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, rows_odd, one_mul]

theorem trace_checks (H : Fin 16 → F₂) (r : Fin 4) :
    ∑ j, D r j * trace H j = 0 := by
  simp only [trace,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, checks_zero, zero_mul, Finset.sum_const_zero]

def active (H : Fin 16 → F₂) : Finset (Fin 15) :=
  Finset.univ.filter fun j => trace H j ≠ 0

theorem F₂_one_of_nonzero (x : F₂) (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> simp_all

theorem active_parity (H : Fin 16 → F₂) : ((active H).card : F₂) = ∑ i, H i := by
  rw [← trace_odd H]
  calc
    ((active H).card : F₂) = ∑ _j ∈ active H, (1:F₂) := by simp
    _ = ∑ j, trace H j := by
      rw [active,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : trace H j = 0
      · simp [h]
      · simp [h,F₂_one_of_nonzero _ h]

theorem active_not_singleton (H : Fin 16 → F₂) : (active H).card ≠ 1 := by
  intro hc
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  have hj0 : trace H j ≠ 0 := by
    have HJ : j ∈ active H := by simp [hj]
    simpa [active] using HJ
  obtain ⟨r,hr⟩ := checks_cover j
  have hzero (i : Fin 15) (hi : i ≠ j) : trace H i = 0 := by
    by_contra ht
    have HJ : i ∈ active H := by simp [active,ht]
    simpa [hj,hi] using HJ
  have hh := trace_checks H r
  have hs : ∑ i : Fin 15, D r i * trace H i = D r j * trace H j := by
    apply Finset.sum_eq_single j
    · intro i _ hi
      simp [hzero i hi]
    · simp
  rw [hs,hr,F₂_one_of_nonzero _ hj0,one_mul] at hh
  exact one_ne_zero hh

theorem odd_rows_satisfied (H : Fin 16 → F₂) (h : ∑ i, H i = 1) :
    3 ≤ (active H).card := by
  have hcast : ((active H).card : F₂) = 1 := (active_parity H).trans h
  have h1 := active_not_singleton H
  by_contra hl
  have he : (active H).card = 0 ∨ (active H).card = 2 := by omega
  rcases he with he|he <;> rw [he] at hcast <;> exact (by decide : (0:F₂) ≠ 1) hcast
end TIR2V106OddRows
#print axioms TIR2V106OddRows.rows_odd
#print axioms TIR2V106OddRows.checks_zero
#print axioms TIR2V106OddRows.checks_cover
#print axioms TIR2V106OddRows.odd_rows_satisfied
