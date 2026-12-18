import TIR3RegionBoundary
import TIR3TreeMixtureReadout

open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11
open TIR3.RegionConnectivity TIR3.RegionReadout TIR3.RegionRestriction TIR3.RegionBoundary

namespace TIR3.PartitionCut
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false

open TIR3.TreePartitionExtract TIR3.TreeMixtureReadout
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

def split (R : I → Cells S → Prop) (P : Finset I) (a : J) : Prop :=
  TIR3.TreeMixtureReadout.cut R P (bridgeVertex S a false) (bridgeVertex S a true)

theorem cut_symm (R : I → Cells S → Prop) (P : Finset I) (u v : Cells S) :
    cut R P u v ↔ cut R P v u := by unfold TIR3.TreeMixtureReadout.cut; aesop

theorem boundary_subset (R : I → Cells S → Prop) (P : Finset I) (p : Partition R P)
    (i : I) (hi : i ∈ P) (a : J) (h : boundary M S (R i) a) : split M S R P a := by
  rintro ⟨j,hj,hf,ht⟩
  obtain ⟨u,v,uv,hd⟩ := h
  have H (c : Cells S) (h : R j c) (ei : R i c) : i = j := p.1 i hi j hj c ei h
  have parts (x y : Cells S) (h : quotientAdj S a x.val y.val) :
      (x = bridgeVertex S a false ∧ y = bridgeVertex S a true) ∨
      (x = bridgeVertex S a true ∧ y = bridgeVertex S a false) :=
    ((quotient_one_edge_per_index S a).2 _ _ h).imp
      (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩) (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
  rcases parts u v uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hd ⟨fun h => (H _ hf h).symm ▸ ht,fun h => (H _ ht h).symm ▸ hf⟩
  · exact hd ⟨fun h => (H _ ht h).symm ▸ hf,fun h => (H _ hf h).symm ▸ ht⟩

/-- Global split cuts simultaneously recover the region attached to every
selected nonempty connected column, as a fibre of its kept coordinates. -/
theorem fibre (R : I → Cells S → Prop) (P : Finset I) (p : Partition R P)
    (cub : Cubic (Adjacent G)) (bc : Biconn (Adjacent G)) {s t : V} (hs : Adjacent G s t)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (i : I) (hi : i ∈ P) (conn : Conn (cellGraph S).Adj (R i))
    (c : Cells S) (hc : R i c) :
    R i = fibreRegion M S (split M S R P) (fun j => c.val j) := by
  classical
  funext d
  apply propext
  constructor
  · intro hd j
    have path := conn d c hd hc
    apply reach_closed (cellGraph S).Adj path (Q := fun q : Cells S => d.val j = q.val j) rfl
    rintro a b ⟨ha,hb,k,u,v,hu,hv,uv⟩ eq
    have ne : j.val ≠ k := by
      intro h
      have hk : split M S R P k := h ▸ j.property
      have AB : quotientAdj S k a.val b.val := ⟨u,v,hu,hv,uv⟩
      rcases (quotient_one_edge_per_index S k).2 _ _ AB with ab|ab
      · exact hk ⟨i,hi,(show a = bridgeVertex S k false from Subtype.ext ab.1) ▸ ha,
          (show b = bridgeVertex S k true from Subtype.ext ab.2) ▸ hb⟩
      · exact hk ⟨i,hi,(show b = bridgeVertex S k false from Subtype.ext ab.2) ▸ hb,
          (show a = bridgeVertex S k true from Subtype.ext ab.1) ▸ ha⟩
    exact eq.trans ((congrFun hu j).symm.trans ((aux_other_bits S ne uv).trans (congrFun hv j)))
  · intro h
    have E := region_boundary_fibre M S (R i) conn cub bc hs ho c hc
    rw [E]
    intro a
    exact h ⟨a.val,boundary_subset M S R P p i hi a.val a.property⟩

theorem literal_of_selected (L : Labelling G) (R : I → Cells S → Prop)
    (P : Finset I) [DecidablePred (split M S R P)] (p : Partition R P)
    (bc : Biconn (Adjacent G)) {s t : V} (hs : Adjacent G s t)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (i : I) (hi : i ∈ P) (conn : Conn (cellGraph S).Adj (R i))
    (c : Cells S) (hc : R i c) :
    ∃ k : PieceIndex (restrictLabels M S (split M S R P)),
      regionMask M S L (R i) = allColumn (fromLabelling L) (netSym (G := G)) (.inl k) := by
  classical
  let B := restrictLabels M S (split M S R P)
  let N := fromLabelling L
  obtain ⟨x,_,xb⟩ := Finset.mem_image.mp c.property
  let y := projectCopy M S (split M S R P) x
  let k : PieceIndex B := ⟨y.bits,bitVec_mem y⟩
  refine ⟨k,?_⟩
  change regionMask M S L (R i) = pieceMask N B y.bits
  calc
    _ = regionMask M S L (fibreRegion M S (split M S R P) (fun j => c.val j)) :=
      congrArg (regionMask M S L) (fibre M S R P p (cubic_numbering N) bc hs ho i hi conn c hc)
    _ = pieceMask N B (fun j => c.val j) := mask_restriction M S L _ _
    _ = _ := congrArg (pieceMask N B) (funext fun j => (congrFun xb j).symm)

theorem literal_of_piece (L : Labelling G) (R : I → Cells S → Prop)
    (P : Finset I) [DecidablePred (split M S R P)] (p : Partition R P)
    (bc : Biconn (Adjacent G)) {s t : V} (hs : Adjacent G s t)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (conn : ∀ i ∈ P, Conn (cellGraph S).Adj (R i))
    (k : PieceIndex (restrictLabels M S (split M S R P))) :
    ∃ i ∈ P, regionMask M S L (R i) =
      allColumn (fromLabelling L) (netSym (G := G)) (.inl k) := by
  classical
  let A := split M S R P
  let B := restrictLabels M S A
  let N := fromLabelling L
  obtain ⟨y,_,yb⟩ := Finset.mem_image.mp k.property
  let x : Copy S := copyAt S y.orig
    (fun j => if h : A j then y.bits ⟨j,h⟩ else S.side j y.orig) (by
      intro j hj
      by_cases h : A j
      · simpa only [dif_pos h] using y.fixed ⟨j,h⟩ hj
      · simp [h])
  let c := cell M S x
  obtain ⟨i,hi,hc⟩ := p.2 c
  refine ⟨i,hi,?_⟩
  have E := fibre M S R P p (cubic_numbering N) bc hs ho i hi (conn i hi) c hc
  change regionMask M S L (R i) = pieceMask N B k.val
  rw [E,mask_restriction]
  apply congrArg (pieceMask N B)
  funext j
  change x.bits j = k.val j
  have e : x.bits j = y.bits j := dif_pos j.property
  exact e.trans ((trim_mem (Finset.mem_univ j)).symm.trans (congrFun yb j))

end TIR3.PartitionCut

#print axioms TIR3.PartitionCut.fibre
#print axioms TIR3.PartitionCut.literal_of_selected

#print axioms TIR3.PartitionCut.literal_of_piece
