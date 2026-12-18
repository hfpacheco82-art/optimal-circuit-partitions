import AM13SelectedFamily
import TIR3OriginalResiduals
import TIR3OriginalClosedRigidity
import TIR3CellPaint
import TIR3ExactResidual
import TIR3SplitFrame
import TIR3SeparatorSides
import AM13PhysicalLocalize
import AM13ColourLocalize

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.SplitFrame TIR3.NumberingRoundtrip TIR2.AM13.Tree
open TIR3.PhysicalPalettePaths TIR3.TricolourGraph TIR2.AM13.Colour

open _root_.AM11.V98

namespace TIR3.MasterRestriction
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

def Eligible (e f : E) : Prop := f ≠ e ∧ ∃ u v, G.ends f = {u,v} ∧ SplitEdge (Adjacent G) u v

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem article_restrict_reconstruction (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) (b : I)
    (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hhalves : ∀ i, halfAt L s e (m i) = halfAt L t e (m i))
    (hcard : Fintype.card I = Fintype.card V + 1)
    (hS : 2 ≤ (marked r).card)
    (f : U ↪ E) (M0 : SplitSpec (I := U) (Adjacent G)) (B0 : SideLabels M0)
    (ends0 : ∀ i, G.ends (f i) = {M0.left i,M0.right i})
    (eligible : ∀ j, Eligible (G := G) e j → ∃ i, f i = j)
    (noOpen : ∀ i, ¬ Ends (M := M0) s t i) :
    ∃ A : Finset U, Set.range m =
      Set.range (allColumn (L := restrictLabels M0 B0 (· ∈ A))
        (fromLabelling L) (netSym (G := G))) := by
  classical
  obtain ⟨d,cv,he,hmin,opening,⟨tree,card⟩,_,_,_,_,_⟩ :=
    TIR3.OriginalResiduals.article_residuals L e s t st hend bc b r m own hm hport hhalves hcard hS
  let S := marked r
  let P := keep L e S d cv
  let A := univ.filter (fun i => P (f i))
  let M := restrictSpec M0 (· ∈ A)
  let B := restrictLabels M0 B0 (· ∈ A)
  let N := fromLabelling L
  let sym := netSym (G := G)
  let irr := netIrr (G := G)
  let D := allColumn (L := B) N sym
  have hs : Adjacent G s t := ⟨st,e,hend⟩
  have notOpen (i : {i // i ∈ A}) : ¬ Ends (M := M) s t i := noOpen i.val
  have hkeep (i : {i // i ∈ A}) : P (f i.val) := (mem_filter.mp i.property).2
  have ends (i : {i // i ∈ A}) : G.ends (f i.val) = {M.left i,M.right i} := ends0 i.val
  have joined (i : {i // i ∈ A}) : (J L e S d cv).Adj (M.left i) (M.right i) :=
    ⟨M.distinct i, f i.val, hkeep i, ends i⟩
  have pair {u v : V} (H : (J L e S d cv).Adj u v)
      (x : {x : V // x ∈ S})
      (hx : componentOf L e S d cv x = componentOf L e S d cv ⟨u,(J_adj_selected L e S d cv H).1⟩) :
      x.val = u ∨ x.val = v :=
    (pair_fibre L e S d cv card (u := ⟨u,(J_adj_selected L e S d cv H).1⟩)
      (v := ⟨v,(J_adj_selected L e S d cv H).2⟩) H x hx).imp (congrArg Subtype.val) (congrArg Subtype.val)
  have isSelected (x : V) : x ∈ S ↔ ∃ i, Endpoint M i x := by
    constructor
    · intro hx
      obtain ⟨y,hxy⟩ := selected_neighbor L e S d cv card ⟨x,hx⟩
      let u : {x : V // x ∈ S} := ⟨x,hx⟩
      let v : {x : V // x ∈ S} := ⟨y,(J_adj_selected L e S d cv hxy).2⟩
      have H : (J L e S d cv).Adj u.val v.val := hxy
      have pf := pair_fibre L e S d cv card H
      obtain ⟨du,_⟩ := TIR3.RepeatedPairColour.degree_of_pair L e S d cv H pf
      obtain ⟨g,hg,heG,hsep⟩ :=
        TIR3.PhysicalPairSeparation.pair_is_separator L e S d cv hmin opening H du pf tree
      obtain ⟨_,i,hi,hEnds⟩ := hxy
      have ei : g = i := G.simple (heG.trans hEnds.symm)
      obtain ⟨j,hj⟩ := eligible i ⟨ei ▸ hg,x,y,hEnds,hsep⟩
      let k : {i // i ∈ A} := ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hi⟩⟩
      have hp : x ∈ G.ends (f k.val) := by change x ∈ G.ends (f j); rw [hj,hEnds]; simp
      rw [ends k] at hp
      exact ⟨k,by simpa [Endpoint] using hp⟩
    · rintro ⟨i,hi⟩
      apply (hkeep i).2.1
      rw [ends i]
      simpa [Endpoint] using hi
  have residuals (i : {i // i ∈ A}) :
      ∃ j : {i : I // keepR r i = true}, m j.val = DMask (M := M) N sym i := by
    let u : {x : V // x ∈ S} := ⟨M.left i,(J_adj_selected L e S d cv (joined i)).1⟩
    refine ⟨colour S d cv u 3,?_⟩
    rw [← he]
    exact TIR3.ExactResidual.repeated_is_residual L e S d cv hmin M bc opening i
      (joined i) (pair (joined i)) tree
  have exterior (x : V) (hx : x ∉ S) : ∃ j, m j = singleTrio x := by
    let p : Pt V := (x,0)
    let j := r p
    have H := TIR3.OriginalClosedRigidity.canon_corner x 0
    have hn : rc r j ≠ lc r none := by
      intro hj
      apply hx
      exact (mem_marked r x).mpr ((congrArg (lc r) H).symm.trans ((aligned r p).trans hj))
    obtain ⟨y,hy⟩ := TIR3.OriginalClosedRigidity.original_closed_rigidity L e s t st hend bc b r m own
      hm hport hhalves hcard j hn
    have hp : p ∈ toPointSet (canonMask (.some y)) := by
      have hh := (own j p).mpr rfl
      simpa only [hy,canonMask,partitionCols] using hh
    have eq : x = y := Option.some.inj (H.symm.trans ((canon_spec (.some y) p).mp hp))
    exact ⟨j,eq.symm ▸ hy⟩
  have lift (z : AllIndex B) : ∃ j, D z = m j := by
    rcases z with z|k|u
    · obtain ⟨x,hx⟩ := seenVec_exists z
      let c := TIR3.CellPaint.paint L S d cv B x
      have H := TIR3.CellPaint.piece_is_colour L e S d cv hmin B isSelected joined card opening bc tree hs notOpen x
      refine ⟨c.val,?_⟩
      change pieceMask N B z.val = m c.val
      rw [← hx,H,he]
    · obtain ⟨j,hj⟩ := residuals k
      exact ⟨j.val,hj.symm⟩
    · obtain ⟨j,hj⟩ := exterior u.val (fun h => by
        obtain ⟨i,hi⟩ := (isSelected u.val).mp h
        exact u.property i hi)
      refine ⟨j,?_⟩
      change TMask u.val = m j
      rw [hj]
      funext a
      rfl
  refine ⟨A,?_⟩
  change Set.range m = Set.range D
  apply Set.Subset.antisymm
  · rintro a ⟨j,rfl⟩
    obtain ⟨⟨v,k⟩,hp⟩ := (hm j).1
    obtain ⟨z,hz,_⟩ := allColumn_cover (L := B) N sym irr v k
    obtain ⟨l,hl⟩ := lift z
    have hselect : selected (m l v) k = true := by
      have H : hasPoint (D z v) k = true := hz
      rw [hl] at H
      exact (show hasPoint (m l v) k = selected (m l v) k from by fin_cases k <;> rfl) ▸ H
    have hml := (own l (v,k)).mp ((mem_toPointSet _ _ _).mpr hselect)
    have hEq : l = j := hml.symm.trans ((own j (v,k)).mp hp)
    exact ⟨z,hEq ▸ hl⟩
  · rintro a ⟨z,rfl⟩
    obtain ⟨j,hj⟩ := lift z
    exact ⟨j,hj.symm⟩

end TIR3.MasterRestriction

#print axioms TIR3.MasterRestriction.article_restrict_reconstruction
