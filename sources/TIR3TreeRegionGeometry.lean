import TIR3RegionDimension

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11
open TIR3.RegionConnectivity TIR3.RegionReadout TIR3.RegionDimension

namespace TIR3.TreeRegionGeometry

variable {X : Type*} [Fintype X] (T : SimpleGraph X)
set_option linter.unusedSectionVars false

abbrev Region := {R : Finset X // R.Nonempty ∧ Conn T.Adj (· ∈ R)}

noncomputable instance : Fintype (Region T) := Fintype.ofFinite _

def contains (R : Region T) (v : X) : Prop := v ∈ R.val

noncomputable def singleton (v : X) : Region T :=
  ⟨{v}, Finset.singleton_nonempty _, fun a b ha hb => by
    have ea := Finset.mem_singleton.mp ha
    have eb := Finset.mem_singleton.mp hb
    subst a; subst b
    exact .refl⟩

theorem singleton_contains (u v : X) : contains T (singleton T u) v ↔ u = v := by
  simp [contains,singleton,eq_comm]

def Q : Set (Region T → ℝ) :=
  weights (coverage (contains T)) (fun _ => 1)

theorem qw_iff (z : Region T → ℝ) :
    z ∈ Q T ↔ (∀ r, 0 ≤ z r) ∧ ∀ v, ∑ r : Region T, (if contains T r v then z r else 0) = 1 := by
  constructor
  · intro h
    exact ⟨h.1,fun v => congrFun h.2 v⟩
  · intro h
    exact ⟨h.1,funext h.2⟩

theorem region_dimension :
    Module.finrank ℝ (vectorSpan ℝ (Q T)) = Fintype.card (Region T) - Fintype.card X :=
  dimension (contains T) (singleton T) (singleton_contains T)

variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)

include L in
theorem opened_dimension {s t : V} {q : E} (st : s ≠ t) (he : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (ho : ∀ i, ¬ Ends (M := M) s t i) :
    Module.finrank ℝ (vectorSpan ℝ (Q (cellGraph S))) =
      Fintype.card (Region (cellGraph S)) - Fintype.card J - 1 := by
  have hc := (opened_cell_tree S (netSym (G := G)) (netIrr (G := G))
    (cubic_numbering (fromLabelling L)) bc (show Adjacent G s t from ⟨st,q,he⟩) ho).2
  rw [region_dimension,hc,Nat.sub_sub]

end TIR3.TreeRegionGeometry

#print axioms TIR3.TreeRegionGeometry.qw_iff
#print axioms TIR3.TreeRegionGeometry.opened_dimension
