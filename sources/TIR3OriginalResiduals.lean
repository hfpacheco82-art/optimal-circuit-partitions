import TIR3OriginalOptimumPairs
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

namespace TIR3.OriginalResiduals
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

theorem article_residuals (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) (b : I)
    (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hhalves : ∀ i, halfAt L s e (m i) = halfAt L t e (m i))
    (hcard : Fintype.card I = Fintype.card V + 1)
    (hS : 2 ≤ (marked r).card) :
    let S := marked r
    let Pick := {i : I // keepR r i = true}
    ∃ d : Pick → CompressedData (G := G) S,
      ∃ cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true,
      (∀ j : Pick, reconstruct S (d j) = m j.val) ∧
      (∀ j : Pick, IsLiteralCircuit L (toPointSet (reconstruct S (d j)))) ∧
      (∀ (v : {x : V // x ∈ S}) (i : Fin 3),
        L.port v.val i = e → (active (colour S d cv v) i).card ≤ 1) ∧
      (let comp := componentOf L e S d cv
       (incidence (row comp (fun x => totalPal S d cv x.val))).IsTree ∧
         ∀ k, (fibre comp k).card = 2) ∧
      ∃ M : SplitSpec (I := Kept L e S d cv) (Adjacent G),
        (∀ i, G.ends i.val = {M.left i,M.right i}) ∧
        (∀ i, (J L e S d cv).Adj (M.left i) (M.right i)) ∧
        (∀ x, x ∈ S ↔ ∃ i, Endpoint M i x) ∧
        (∀ i, ∃ j : Pick, m j.val = DMask (M := M) (fromLabelling L) (netSym (G := G)) i) := by
  classical
  intro S Pick
  obtain ⟨d,cv,he,tree,card⟩ :=
    TIR3.OriginalOptimumPairs.article_passage_pairs L e s t st hend bc b r m own hm hport hhalves hcard hS
  obtain ⟨same,_,loc,_,_,_⟩ :=
    TIR2.AM13.article_passage_localization L e s t st hend bc b r m own hm hport hhalves hcard
  have hmin (j : Pick) : IsLiteralCircuit L (toPointSet (reconstruct S (d j))) := by
    rw [he]
    exact (literalCircuit_iff_minimal _ _).mpr (loc j).1
  let psg : Pick := ⟨b,(keepR_true r b).mpr same⟩
  have only (v : {x : V // x ∈ S}) (j : Pick) (h : j ≠ psg) :
      e ∉ localActive L (reconstruct S (d j)) v.val := by
    have hj : j.val ≠ b := fun heq => h (Subtype.ext heq)
    rw [he]
    intro hv
    have hEnd := local_active_end L _ _ hv
    rw [hend] at hEnd
    have zeroS : halfAt L s e (m j.val) = 0 := by simp [hport,hj]
    have zeroT : halfAt L t e (m j.val) = 0 := (hhalves j.val).symm.trans zeroS
    rcases mem_insert.mp hEnd with hvs | hvt
    · rw [hvs] at hv
      rw [halfAt_eq,if_pos hv] at zeroS
      exact one_ne_zero zeroS
    · have hvt' := mem_singleton.mp hvt
      rw [hvt'] at hv
      rw [halfAt_eq,if_pos hv] at zeroT
      exact one_ne_zero zeroT
  let F := J L e S d cv
  let comp := componentOf L e S d cv
  have opening := TIR3.OpeningColour.singleton_from_passage L e S d cv psg only
  have sep {u v : V} (huv : (J L e S d cv).Adj u v) :
      ∃ f, f ≠ e ∧ G.ends f = {u,v} ∧ SplitEdge (Adjacent G) u v := by
    let U : {x : V // x ∈ S} := ⟨u,(J_adj_selected L e S d cv huv).1⟩
    let V' : {x : V // x ∈ S} := ⟨v,(J_adj_selected L e S d cv huv).2⟩
    have H : (J L e S d cv).Adj U.val V'.val := huv
    have pair := pair_fibre L e S d cv card H
    obtain ⟨du,_⟩ := TIR3.RepeatedPairColour.degree_of_pair L e S d cv H pair
    exact TIR3.PhysicalPairSeparation.pair_is_separator L e S d cv hmin opening H du pair tree
  obtain ⟨M,ends,joined,selected⟩ := split_frame L e S d cv bc card (fun h => sep h)
  refine ⟨d,cv,he,hmin,opening,⟨tree,card⟩,M,ends,joined,selected,?_⟩
  intro i
  let u : {x : V // x ∈ S} := ⟨M.left i,(J_adj_selected L e S d cv (joined i)).1⟩
  let v : {x : V // x ∈ S} := ⟨M.right i,(J_adj_selected L e S d cv (joined i)).2⟩
  have H : (J L e S d cv).Adj u.val v.val := joined i
  have pair (x : {x : V // x ∈ S})
      (hx : componentOf L e S d cv x = componentOf L e S d cv u) :
      x.val = M.left i ∨ x.val = M.right i :=
    (pair_fibre L e S d cv card H x hx).imp (congrArg Subtype.val) (congrArg Subtype.val)
  refine ⟨colour S d cv u 3,?_⟩
  rw [← he]
  exact TIR3.ExactResidual.repeated_is_residual L e S d cv hmin M bc opening i (joined i) pair tree

end TIR3.OriginalResiduals

#print axioms TIR3.OriginalResiduals.article_residuals
