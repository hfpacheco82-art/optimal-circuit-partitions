import AM13SelectedFamily
import AM11V97Spectrum

open TIR2.V57.Geometry TIR2.V88.Separators TIR2.V80 TIR2.M08.V88 TIR2.CP07.V99.AM11
open TIR2.V87.AM13 TIR2.Amigo05.V70 TIR2.AM11.V97 TIR2.V87.NetworkOpening
open TIR2.CP07.V96
open scoped BigOperators symmDiff
open Classical

namespace TIR2.AM13.Tree
noncomputable section
set_option linter.unusedSectionVars false

local instance retainedFintype {V I : Type*} [Finite V] {adj : V → V → Prop}
    (M : SplitSpec (I:=I) adj) : Fintype (Retained M) := Fintype.ofFinite _

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] {G : Network V E}

/-- Rank on the actual occurrence overlap after cancelling unchanged
trios. It uses exactly the full-selection indices and the passage
of physicalPartition, not a separately chosen full split or labels. -/
theorem full_selection_overlap_rank (N : Numbering (adj := Adjacent G))
    (M : SplitSpec (I:=I) (Adjacent G)) (L : SideLabels M)
    {s t : V} {q : E} (hst : s ≠ t) (he : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (ho : ∀ i, ¬ Ends (M:=M) s t i) (x y : Copy L)
    (hx : x.orig = s) (hy : y.orig = t) (hxy : x.bits = y.bits)
    (hI : 0 < Fintype.card I) :
    let S := restricted M L Finset.univ
    let ho' := restricted_hopen M ho Finset.univ
    let hs : Adjacent G s t := ⟨hst,q,he⟩
    ∃ b : Right S,
      rightIndex S b = cell M L Finset.univ x ∧
      let f := openedLabels S netSym netIrr (cubic_numbering N) bc hs ho' b
      Module.finrank Bit
        (LinearMap.range (TIR2.CP07.V96.incidence
          (f ∘ lft S) (f ∘ rgt S N netSym netIrr))) = 4 * Fintype.card I + 1 := by
  intro S ho' hs
  have P : Fintype.card {i : I // i ∈ (Finset.univ : Finset I)} = Fintype.card I := by
    rw [Fintype.card_coe, Finset.card_univ]
  haveI : Nonempty {i : I // i ∈ (Finset.univ : Finset I)} := Fintype.card_pos_iff.mp (P.symm ▸ hI)
  obtain ⟨j,k,b,hj,hk,hl,hr,_,h_rank⟩ :=
    physical_split_spectrum S N netSym netIrr (cubic_numbering N) bc hs ho'
  refine ⟨b,?_,?_⟩
  · have H := lift_identifies_passage M L N netSym netIrr ho Finset.univ x y hx hy hxy j hj
    exact (H (rightIndex S b)).mp ((hl (rightIndex S b)).mpr rfl)
  · simpa only [P] using h_rank

#print axioms full_selection_overlap_rank
end
end TIR2.AM13.Tree
