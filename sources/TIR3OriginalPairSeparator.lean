import TIR3OriginalOptimumPairs
import TIR3RepeatedPairColour
import AM13PhysicalLocalize
import AM13ColourLocalize

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.PhysicalPalettePaths TIR3.TricolourGraph TIR2.AM13.Colour

namespace TIR3.OriginalPairSeparator
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

theorem article_pair_separators (e : E) (s t : V) (st : s ≠ t)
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
      ∀ (u v : {x : V // x ∈ S}), (J L e S d cv).Adj u.val v.val →
        (∃ f, f ≠ e ∧ G.ends f = {u.val,v.val} ∧ SplitEdge (Adjacent G) u.val v.val) ∧
          colour S d cv u 3 = colour S d cv v 3 := by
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
  refine ⟨d,cv,he,?_⟩
  intro u v huv
  have unv : u ≠ v := fun h => huv.1 (congrArg Subtype.val h)
  have hc : comp v = comp u := Subtype.ext (ConnectedComponent.sound huv.symm.reachable)
  have hsub : ({u,v} : Finset {x : V // x ∈ S}) ⊆ fibre comp (comp u) := by
    intro w hw
    rcases mem_insert.mp hw with hh | hh
    · subst w; simp [fibre]
    · have h := mem_singleton.mp hh
      subst w
      exact mem_filter.mpr ⟨mem_univ _,hc⟩
  have eqF : ({u,v} : Finset {x : V // x ∈ S}) = fibre comp (comp u) :=
    eq_of_subset_of_card_le hsub (by rw [card]; simp [unv])
  have pair (x : {x : V // x ∈ S}) (hx : comp x = comp u) : x = u ∨ x = v := by
    have hm : x ∈ ({u,v} : Finset {x : V // x ∈ S}) := by
      rw [eqF]
      exact mem_filter.mpr ⟨mem_univ _,hx⟩
    simpa using hm
  obtain ⟨du,_⟩ := TIR3.RepeatedPairColour.degree_of_pair L e S d cv huv pair
  exact ⟨TIR3.PhysicalPairSeparation.pair_is_separator L e S d cv hmin opening huv du pair tree,
    TIR3.RepeatedPairColour.repeated_colour_agrees L e S d cv hmin bc opening huv pair tree⟩

end TIR3.OriginalPairSeparator

#print axioms TIR3.OriginalPairSeparator.article_pair_separators
