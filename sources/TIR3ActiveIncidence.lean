import AM13LiteralLP
import TIR3TerminalMasks

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99.AM11 TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening

namespace TIR3.ActiveIncidence

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E}

/-- The incidence is active when the endpoint contributes odd parity,
independently of the closed column sum over the two endpoints. -/
def localParity (L : Labelling G) (C : Finset (V × Fin 4)) (v : V) (e : E) : ZMod 2 :=
  ∑ p ∈ C, halfSig L v e p

def active (L : Labelling G) (C : Finset (V × Fin 4)) (v : V) (e : E) : Prop :=
  localParity L C v e = 1

theorem closed_coordinate_add (L : Labelling G) (C : Finset (V × Fin 4))
    {u v : V} {e : E} (hne : u ≠ v) (hend : G.ends e = {u,v}) :
    (∑ p ∈ C, signature L p e) = localParity L C u e + localParity L C v e := by
  let m := fromPointSet C
  have H : toPointSet m = C := pointSetEquiv.right_inv C
  simpa only [localParity,halfAt,H] using closed_row L e hne hend m

theorem retained_endpoints_agree (L : Labelling G) (C : Finset (V × Fin 4))
    {u v : V} {e q : E} (hne : u ≠ v) (hend : G.ends e = {u,v}) (heq : e ≠ q)
    (relation : ∀ r, ∑ p ∈ C, openSig L q p r = 0) :
    localParity L C u e = localParity L C v e := by
  have h := closed_coordinate_add L C hne hend
  have hz : (∑ p ∈ C, signature L p e) = 0 := relation ⟨e,heq⟩
  rw [hz] at h
  have dichotomy : ∀ x y : ZMod 2, 0 = x + y → x = y := by decide
  exact dichotomy _ _ h

theorem parity_is_three_occurrences {s t : V} {q : E} (L : Labels G s t q)
    (C : Finset (V × Fin 4)) (v : V) (i : Fin 3) :
    localParity (toLabelling L) C v ((L.edge v i).val) =
      ((Finset.univ.filter (fun j : Fin 4 => j.val ≠ i.val ∧ (v,j) ∈ C)).card : ZMod 2) := by
  have h := (flag_half_eq L C v i).symm
  rw [flag_maskSubset] at h
  simpa [localParity] using h

/-- Identify the explicit mask audit with the same table used by the hereditary LP. -/
theorem local_terminal_table_matches_heritage : ∀ m : Fin 16,
    flag m 0 = TIR3.TerminalMasks.f0 m ∧
    flag m 1 = TIR3.TerminalMasks.f1 m ∧
    flag m 2 = TIR3.TerminalMasks.f2 m ∧
    price m = TIR3.TerminalMasks.charge m := by decide

#print axioms closed_coordinate_add
#print axioms retained_endpoints_agree
#print axioms parity_is_three_occurrences
#print axioms local_terminal_table_matches_heritage
end TIR3.ActiveIncidence
