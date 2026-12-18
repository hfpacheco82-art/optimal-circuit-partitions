import AM13ColourPhysical
import AM11V99Localize

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99.AM11
open TIR2.AM13.Colour
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)
variable (r : Pt V → I) (m : I → V → Mask)
variable (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
variable (hmin : ∀ i, minimal L (m i))
include own hmin

theorem three_marked_impossible_structural (conn : DeleteConnected G)
    (hc : Fintype.card {i : I // keepR r i = true} = (marked r).card + 1) :
    (marked r).card ≠ 3 := by
  classical
  intro hk
  let S := marked r
  let a : Fin 3 ≃ {v : V // v ∈ S} := Fintype.equivOfCardEq (by simpa [S] using hk.symm)
  let b : Fin 4 ≃ {i : I // keepR r i = true} := Fintype.equivOfCardEq (by
    simp [hc,hk])
  let D (j : Fin 4) : OriginalRelations L S :=
    ⟨m (b j).val,(hmin _).1,picked_onlyStars r m own (b j)⟩
  let d (j : Fin 4) := compress L S (D j)
  have he (j : Fin 4) : reconstruct S (d j) = m (b j).val :=
    reconstruct_compress L S (D j)
  have impossible : Fintype.card (Fin 4) ≤ 3 := by
    refine physical_colour_bound L S a d ?_ ?_ conn ?_
    · intro j
      rw [he]
      exact (literalCircuit_iff_minimal _ _).mpr (hmin _)
    · intro j v
      rw [he]
      exact picked_noTrio r m own (b j) _
    · intro p
      obtain ⟨w,hw,hu⟩ := picked_cover r m own p
      refine ⟨b.symm w,by simpa only [he,b.apply_symm_apply] using hw,?_⟩
      intro j hj
      have H := hu (b j) (by simpa only [he] using hj)
      exact b.injective (H.trans (b.apply_symm_apply _).symm)

  simp at impossible

#print axioms three_marked_impossible_structural
end TIR2.CP07.V99.AM11
