import TIR3RegionBoundary
import TIR3ExactRegion

open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11
open TIR3.RegionConnectivity TIR3.RegionReadout TIR3.RegionRestriction TIR3.RegionBoundary

namespace TIR3.RegionRealize
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false

theorem realization (R : Cells S → Prop) [DecidablePred (boundary M S R)]
    (connected : Conn (cellGraph S).Adj R) (nonempty : ∃ c, R c)
    (bc : Biconn (Adjacent G)) {s t : V} {q : E} (st : s ≠ t) (he : G.ends q = {s,t})
    (ho : ∀ i, ¬ Ends (M := M) s t i) :
    let B := restrictLabels M S (boundary M S R)
    let N := fromLabelling L
    (∃ i : PieceIndex B, regionMask M S L R = allColumn N (netSym (G := G)) (.inl i)) ∧
    _root_.M08.V85.Circuit (openSig L q) (toPointSet (regionMask M S L R)) := by
  classical
  intro B N
  obtain ⟨c,hc⟩ := nonempty
  have hs : Adjacent G s t := ⟨st,q,he⟩
  have eq := region_boundary_fibre M S R connected (cubic_numbering N) bc hs ho c hc
  obtain ⟨x,_,xb⟩ := Finset.mem_image.mp c.property
  let y := projectCopy M S (boundary M S R) x
  let i : PieceIndex B := ⟨y.bits,bitVec_mem y⟩
  have E : regionMask M S L R = allColumn N (netSym (G := G)) (.inl i) := by
    change regionMask M S L R = pieceMask N B y.bits
    calc
      _ = regionMask M S L (fibreRegion M S (boundary M S R) (fun j => c.val j)) :=
        congrArg (regionMask M S L) eq
      _ = pieceMask N B (fun j => c.val j) := mask_restriction M S L _ _
      _ = _ := congrArg (pieceMask N B) (funext fun j => (congrFun xb j).symm)
  refine ⟨⟨i,E⟩,?_⟩
  have HH := allColumn_minimal_after_open (L := B) N (netSym (G := G)) (netIrr (G := G))
    (cubic_numbering N) bc hs (fun j h => ho j h) (show AllIndex B from .inl i)
  have circ := (pointCircuit_equiv N he _).mpr (pointCircuit_of_open N HH)
  rw [labelling_roundtrip L] at circ
  have pt (m : V → Mask) : points m = toPointSet m := by
    ext ⟨v,j⟩
    rw [points_iff,mem_toPointSet]
    exact (by decide : ∀ (a : Mask) (k : Fin 4), hasPoint a k = true ↔ selected a k = true) _ _
  rw [pt,← E] at circ
  exact circ

end TIR3.RegionRealize

#print axioms TIR3.RegionRealize.realization
