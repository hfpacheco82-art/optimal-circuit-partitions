import TIR3PhysicalPalettePairs
import AM13PhysicalLocalize
import AM13ColourLocalize

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.PhysicalPalettePaths

namespace TIR3.OriginalOptimumPairs
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

/-- From an original admissible optimum with at least two selected
vertices, compress the exact same circuits and prove that every
tricolour component is a pair and the component-colour graph is a tree.
This is the passage-component conclusion, not yet the classification
of all optimal partitions by physical separators. -/
theorem article_passage_pairs (e : E) (s t : V) (st : s ≠ t)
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
      let comp := componentOf L e S d cv
      let pal := fun v : {x : V // x ∈ S} => totalPal S d cv v.val
      (incidence (row comp pal)).IsTree ∧ ∀ K, (fibre comp K).card = 2 := by
  classical
  intro S Pick
  obtain ⟨same,bal,loc,_,_,_⟩ :=
    TIR2.AM13.article_passage_localization L e s t st hend bc b r m own hm hport hhalves hcard
  let D (j : Pick) : OriginalRelations L S :=
    ⟨m j.val,(loc j).1.1,(loc j).2.1⟩
  let d (j : Pick) := compress L S (D j)
  have he (j : Pick) : reconstruct S (d j) = m j.val :=
    reconstruct_compress L S (D j)
  have cv : ∀ p : CompressedOcc G S, ∃! j : Pick, dataBit S (d j) p = true := by
    apply (partition_iff S d).mp
    intro p
    simpa only [he] using picked_cover r m own p
  have hmin (j : Pick) : IsLiteralCircuit L (toPointSet (reconstruct S (d j))) := by
    rw [he]
    exact (literalCircuit_iff_minimal _ _).mpr (loc j).1
  have ht (j : Pick) (v : {x : V // x ∈ S}) : reconstruct S (d j) ≠ singleTrio v.val :=
    he j ▸ (loc j).2.2 v.val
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
  exact ⟨d,cv,he,physical_component_pairs L e S d cv hmin bc hS ht st hend psg only bal⟩

end TIR3.OriginalOptimumPairs

#print axioms TIR3.OriginalOptimumPairs.article_passage_pairs
