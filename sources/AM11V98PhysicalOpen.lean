import AM11V98MetricBridge
import AM11V98OverlapAnchors
import M08V88BuildRows

namespace TIR2.V88.Separators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.CP07.V96
open Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)
variable (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
variable (hopen : ∀ i, ¬ Ends (M := M) s t i)

include hopen in
theorem restricted_hopen (S : Finset I) :
    ∀ i, ¬ Ends (M := restrictSpec M (· ∈ S)) s t i := fun i => hopen i.val

include cub bc hs hopen in
theorem chosenOwner_surjective (S : Finset I) :
    Function.Surjective (chosenOwner M L N sym irr S) := by
  intro c
  have H := allColumn_minimal_after_open (L := restricted M L S) N sym irr cub bc hs
    (restricted_hopen M hopen S) c
  obtain ⟨v,hv⟩ := H.2.1
  obtain ⟨j,hj⟩ := point_of_nonzero _ hv
  exact ⟨(v,j),(chosenOwner_iff M L N sym irr S (v,j) c).mpr hj⟩

include hopen irr in
/-- A common physical lift of the deleted original edge identifies the
passage in every selection. Its closed syndrome is read at the port. -/
theorem lift_identifies_passage (S : Finset I) (x y : Copy L)
    (hx : x.orig = s) (hy : y.orig = t) (hxy : x.bits = y.bits)
    (j : Fin 3) (hj : N.nbr s j = t) :
    ∀ c : SelectIndex M L S, flagAt (allColumn N sym c s) j = true ↔ c = cell M L S x := by
  have hC : flagAt (allColumn N sym (cell M L S x) s) j = true := by
    change flagAt (pieceMask N _ _ s) j = true
    rw [pieceMask_flag]
    refine ⟨projectCopy M L (· ∈ S) x, projectCopy M L (· ∈ S) y,hx,
      hy.trans hj.symm,rfl,?_⟩
    change (fun i : {i // i ∈ S} => y.bits i) = fun i : {i // i ∈ S} => x.bits i
    rw [hxy]
  have hN : ∀ i, ¬ Ends (M:=restrictSpec M (· ∈ S)) s (N.nbr s j) i := by
    rw [hj]
    exact restricted_hopen M hopen S
  obtain ⟨w,hw,hU⟩ := unselected_read (L := restricted M L S) N sym irr s j hN
  intro c
  exact ⟨fun h => (hU c h).trans (hU _ hC).symm,fun e => e.symm ▸ hC⟩

theorem chosen_owner_fibre_masks (S : Finset I) (c : SelectIndex M L S) :
    AM11.V98.fibres (chosenOwner M L N sym irr S) c = points (allColumn N sym c) := by
  ext p
  rw [AM11.V98.mem_fibres,points_iff,chosenOwner_iff]

#print axioms chosenOwner_surjective
#print axioms lift_identifies_passage
#print axioms chosen_owner_fibre_masks
end
end TIR2.V88.Separators
