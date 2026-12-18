import AM11V99Localize
import WB03PhysicalPack
import WB03SinglePartition

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99.WB03

namespace TIR2.CP07.V99.AM11
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)
variable (r : Pt V → I) (m : I → V → Mask)
variable (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
variable (hmin : ∀ i, minimal L (m i))
include own hmin

theorem three_marked_impossible (conn : DeleteConnected G)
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
  apply physical_four_excluded L S a conn d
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

abbrev Chosen (r : Pt V → I) := CP07V98.SwitchIndex (keepL r) (keepR r)

def normalizedMask : Chosen r → V → Mask
  | .inl a => canonMask a.val
  | .inr b => m b.val

omit hmin in
theorem normalized_unique (v : V) (j : Fin 4) :
    ∃! k : Chosen r, selected (normalizedMask r m k v) j = true := by
  let p : Pt V := (v,j)
  let f := CP07V98.switchOwner (canonOwn (V:=V)) r (keepL r) (keepR r) (keep_aligned r)
  have H (k : Chosen r) : selected (normalizedMask r m k v) j = true ↔ f p = k := by
    cases k with
    | inl a =>
      exact ((mem_toPointSet _ v j).symm.trans (canon_spec a.val p)).trans
        (CP07V98.switchOwner_left canonOwn r (keepL r) (keepR r) (keep_aligned r) p a).symm
    | inr b =>
      exact ((mem_toPointSet _ v j).symm.trans (own b.val p)).trans
        (CP07V98.switchOwner_right canonOwn r (keepL r) (keepR r) (keep_aligned r) p b).symm
  exact ⟨f p,(H _).mpr rfl,fun _ h => ((H _).mp h).symm⟩

/-- The selected region with a single changed canonical trio is impossible:
restore all exterior trios, then use the exact one-vertex physical theorem. -/
theorem one_marked_impossible (conn : DeleteConnected G)
    (hcanon : ∀ a : Option V, minimal L (canonMask a))
    (b : {i : I // keepR r i = true})
    (hstars : m b.val ≠ fun _ => TIR2.Amigo05.V70.starMask) :
    (marked r).card ≠ 1 := by
  classical
  intro hcard
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hcard
  have Hmin (k : Chosen r) : minimal L (normalizedMask r m k) := by
    cases k with
    | inl a => exact hcanon a.val
    | inr i => exact hmin i.val
  have ht (v : V) (hn : v ≠ w) : ∃ k : Chosen r, normalizedMask r m k = singleTrio v := by
    have hv : v ∉ marked r := by simpa [hw] using hn
    have hkeep : keepL r (.some v) = false := Bool.eq_false_iff.mpr
      (fun hh => hv ((mem_marked r v).mpr ((keepL_true r _).mp hh)))
    exact ⟨.inl ⟨.some v,hkeep⟩,rfl⟩
  have H := singleton_partition L conn w (normalizedMask r m) Hmin
    (normalized_unique r m own) ht
  have hb : m b.val ∈ Set.range (normalizedMask r m) := ⟨Sum.inr b,rfl⟩
  rw [H] at hb
  obtain ⟨v,hv⟩|hs := hb
  · exact picked_noTrio r m own b v hv.symm
  · exact hstars (Set.mem_singleton_iff.mp hs)

#print axioms three_marked_impossible
#print axioms one_marked_impossible
end TIR2.CP07.V99.AM11
