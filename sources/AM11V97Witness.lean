import AM11V97Assembly

namespace TIR2.AM11.V97
open TIR2.V88.Separators TIR2.V57.Geometry TIR2.Amigo05.V70
open TIR2.CP07.V96
open scoped BigOperators
noncomputable section
local instance retainedFintype {V I : Type*} [Finite V] {adj : V → V → Prop}
    (M : SplitSpec (I := I) adj) : Fintype (Retained M) := Fintype.ofFinite _
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J] (T : SimpleGraph J)
variable [Fintype T.edgeSet]
variable (hpos : ∀ j, 0 < Fintype.card (Inc T j))
variable (hconn : T.Connected) (hbr : ∀ e : T.edgeSet, T.IsBridge e.val)

def witnessNbr : Numbering (adj := glued (assembly T hpos)) :=
  numberingOfCubic (assembly_cubic T hpos)

def witnessLabels : SideLabels (assemblySpec T hpos hbr) :=
  labels _ (glued_symm (assembly T hpos)) (assembly_cubic T hpos)
    (glued_biconn (assembly T hpos) hconn)

include hconn hbr in
/-- The assembled graph has literal integral value |V|+1, in the sense of
an actual feasible partition of minimal circuits. This is not a bound for
unrestricted fractional programs without the v82/v88 fibre contract. -/
theorem witness_literal (l : Leaf T) :
    let N := witnessNbr T hpos
    let A := Enabled (.inr (l,1) : PV T) (.inr (l,2))
    ∃ z, TIR2.M08.V88.LiteralFeasible (pointSig N (A := A)) z ∧
      (∑ c, z c) = (Fintype.card (PV T) : ℝ) + 1 := by
  classical
  exact partition_literal_feasible (witnessNbr T hpos) (witnessLabels T hpos hconn hbr)
    (glued_symm (assembly T hpos)) (glued_irrefl (assembly T hpos))
    (assembly_cubic T hpos) (glued_biconn (assembly T hpos) hconn)
    (assembly_opening T hpos l) (opening_unmarked T hpos l hbr)

theorem witness_minimal_partition (l : Leaf T) :
    let N := witnessNbr T hpos
    let L := witnessLabels T hpos hconn hbr
    let A := Enabled (.inr (l,1) : PV T) (.inr (l,2))
    let sym := glued_symm (assembly T hpos)
    (∀ c : AllIndex L, MinimalOpen N A (allColumn N sym c)) ∧
      (∀ v j, ∃! c : AllIndex L, hasPoint (allColumn N sym c v) j = true) ∧
      Fintype.card (AllIndex L) = Fintype.card (PV T) + 1 := by
  classical
  let L := witnessLabels T hpos hconn hbr
  let N := witnessNbr T hpos
  let a := assembly T hpos
  have hc := assembly_cubic T hpos
  have hb := glued_biconn a hconn
  have hs := assembly_opening T hpos l
  have ho := opening_unmarked T hpos l hbr
  exact ⟨allColumn_minimal_after_open (L := L) N (glued_symm a) (glued_irrefl a) hc hb hs ho,
    allColumn_cover (L := L) N (glued_symm a) (glued_irrefl a),
    num_columns_after_open (L := L) (glued_symm a) (glued_irrefl a) hc hb hs ho⟩

/-- Construction and spectrum on the same physical incidence graph. The
input is the connected-bridge presentation of the tree and an opening
leaf; the occurrence overlap and rank are conclusions, not assumptions. -/
theorem witness_physical_spectrum [Nonempty T.edgeSet] (l : Leaf T) :
    let a := assembly T hpos
    let N := witnessNbr T hpos
    let L := witnessLabels T hpos hconn hbr
    let sym := glued_symm a
    let irr := glued_irrefl a
    let hc := assembly_cubic T hpos
    let hb := glued_biconn a hconn
    let hs := assembly_opening T hpos l
    let ho := opening_unmarked T hpos l hbr
    ∃ (j k : Fin 3) (q : Right L),
      N.nbr (.inr (l,1)) j = .inr (l,2) ∧ N.nbr (.inr (l,2)) k = .inr (l,1) ∧
      (∀ c : AllIndex L, flagAt (allColumn N sym c (.inr (l,1))) j = true ↔ c = rightIndex L q) ∧
      (∀ c : AllIndex L, flagAt (allColumn N sym c (.inr (l,2))) k = true ↔ c = rightIndex L q) ∧
      let e := openedLabels L sym irr hc hb hs ho q
      let lft := e ∘ lft L
      let rgt := e ∘ rgt L N sym irr
      (∀ d : ℤ,
        (∃ h : Retained (assemblySpec T hpos hbr) → Bit,
          CP07V97.effect (incidence lft rgt h) = d) ↔
          -(2 * (Fintype.card T.edgeSet : ℤ)) ≤ d ∧ d ≤ 2 * (Fintype.card T.edgeSet : ℤ)) ∧
      Module.finrank Bit (LinearMap.range (incidence lft rgt)) = 4 * Fintype.card T.edgeSet + 1 := by
  classical
  exact physical_split_spectrum (witnessLabels T hpos hconn hbr) (witnessNbr T hpos)
    (glued_symm (assembly T hpos)) (glued_irrefl (assembly T hpos))
    (assembly_cubic T hpos) (glued_biconn (assembly T hpos) hconn)
    (assembly_opening T hpos l) (opening_unmarked T hpos l hbr)

#print axioms witness_literal
#print axioms witness_minimal_partition
#print axioms witness_physical_spectrum
end
end TIR2.AM11.V97
