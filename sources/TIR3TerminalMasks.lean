import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic

namespace TIR3.TerminalMasks

/-- Corners have indices 0,1,2 and omit the correspondingly indexed incidence.
The star (3) contributes to every incidence. Index 0 is the opening. -/
def bit (m : Fin 16) (j : ℕ) : ℕ := m.val / (2 ^ j) % 2

def f0 (m : Fin 16) := (bit m 1 + bit m 2 + bit m 3) % 2
def f1 (m : Fin 16) := (bit m 0 + bit m 2 + bit m 3) % 2
def f2 (m : Fin 16) := (bit m 0 + bit m 1 + bit m 3) % 2

def charge (m : Fin 16) :=
  bit m 0 + bit m 1 + bit m 2 + bit m 3 + bit m 0 - f0 m

/-- Mask 9 selects the star and minority corner. Mask 14 selects the star and both majority corners. -/
theorem only_opening_may_be_active : ∀ m : Fin 16,
    f1 m = 0 ∧ f2 m = 0 ↔ m = 0 ∨ m = 7 ∨ m = 14 ∨ m = 9 := by decide

theorem terminal_flags_and_charges :
    (f0 0, charge 0) = (0, 0) ∧ (f0 7, charge 7) = (0, 4) ∧
    (f0 14, charge 14) = (1, 2) ∧ (f0 9, charge 9) = (1, 2) := by decide

theorem star_with_either_majority_corner :
    (f0 10, f1 10, f2 10) = (0, 1, 0) ∧
    (f0 12, f1 12, f2 12) = (0, 0, 1) := by decide

theorem both_majority_corners : (f0 6, f1 6, f2 6) = (0, 1, 1) := by decide

#print axioms both_majority_corners
#print axioms only_opening_may_be_active
#print axioms terminal_flags_and_charges
#print axioms star_with_either_majority_corner

end TIR3.TerminalMasks
