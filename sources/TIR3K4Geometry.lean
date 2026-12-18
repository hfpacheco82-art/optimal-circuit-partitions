import M08V85Circuit
import TIR2V106Data
import TIR3K4Pairs

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge

namespace TIR3.K4Geometry

abbrev Vertex := Fin 4
abbrev Edge := Fin 6
abbrev Point := Vertex × Fin 4

def endTable (i : Edge) : Finset Vertex :=
  if i = 0 then {0,1} else if i = 1 then {0,2} else if i = 2 then {0,3} else
  if i = 3 then {1,2} else if i = 4 then {1,3} else {2,3}

def k4 : Network Vertex Edge where
  ends := endTable
  loopless := by decide
  simple := by
    intro x y
    revert x y
    decide
  cubic := by decide

def portTable (v : Vertex) (j : Fin 3) : Edge :=
  if v = 0 then ![0,1,2] j else if v = 1 then ![0,3,4] j else
  if v = 2 then ![1,3,5] j else ![2,4,5] j

theorem ports_injective : ∀ (v : Vertex) (i j : Fin 3),
    portTable v i = portTable v j → i = j := by decide

def label : Labelling k4 where
  port v := ⟨portTable v, ports_injective v⟩
  onboard := by decide

abbrev Kept := {e : Edge // e ≠ 0}
def kept (p : Point) (e : Kept) : ZMod 2 := signature label p e.val
def terminal (v : Vertex) (p : Point) : ZMod 2 := if p.1 = v then signature label p 0 else 0

def idx (p : Point) : Nat := 4 * p.1.val + p.2.val

def point (i : Nat) : Point := (⟨(i/4) % 4, Nat.mod_lt _ (by decide)⟩,
  ⟨i % 4, Nat.mod_lt _ (by decide)⟩)

def support (j : Fin 15) : Finset Point := Finset.univ.filter
  (fun p => TIR2V106Data.bit (TIR2V106Data.masks[j.val]!) (idx p) = 1)

def pivot (j : Fin 15) := point (TIR3.K4Pairs.pivots[j.val]!)

def cert (j : Fin 15) (q : Point) : Finset (Kept) := Finset.univ.filter
  (fun e => TIR2V106Data.bit ((TIR3.K4Pairs.rowCertificates[j.val]!)[idx q]!) (e.val.val) = 1)

/-- The columns after deletion of edge 01 agree with the printed integers. -/
theorem match_open_columns : ∀ (p : Point) (e : Kept),
    kept p e = (TIR2V106Data.bit (TIR2V106Data.opened[idx p]!) e.val.val : ZMod 2) := by
  decide

theorem match_terminal_columns : ∀ p : Point,
    terminal 0 p = (TIR2V106Data.bit 14 (idx p) : ZMod 2) ∧
    terminal 1 p = (TIR2V106Data.bit 224 (idx p) : ZMod 2) := by decide

theorem pivot_in_support : ∀ j, pivot j ∈ support j := by decide

theorem support_closed : ∀ (j : Fin 15) (e : Kept),
    ∑ p ∈ support j, kept p e = 0 := by decide

set_option maxHeartbeats 0 in
theorem cert_pair (j : Fin 15) :
    ∀ q ∈ support j, ∀ p ∈ support j,
      ∑ e ∈ cert j q, kept p e =
        (if p = pivot j then 1 else 0) + (if p = q then 1 else 0) := by
  fin_cases j <;> decide +revert

theorem literal_circuit (j : Fin 15) : M08.V85.Circuit (kept) (support j) := by
  exact M08.V85.circuit_of_pair_witnesses _ _ ⟨pivot j,pivot_in_support j⟩
    (support_closed j) _ (pivot_in_support j) (cert j) (cert_pair j)

theorem support_injective : Function.Injective support := by
  intro i j
  revert i j
  decide

#print axioms match_open_columns
#print axioms match_terminal_columns
#print axioms literal_circuit
#print axioms support_injective

end TIR3.K4Geometry
