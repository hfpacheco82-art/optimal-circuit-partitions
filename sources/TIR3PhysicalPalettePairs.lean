import TIR3PaletteConnectivity
import TIR3TricolourCapacity
import TIR3OpeningColour
import TIR3PalettePairs

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph TIR3.TricolourGraph TIR3.PaletteConnectivity
open TIR3.PaletteIncidenceGraph TIR3.PalettePairs TIR3.PhysicalPalettePaths

namespace TIR3.PhysicalPalettePairs
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))
local notation "F" => J L q S d cv

def SelectedComponent :=
  {K : (F).ConnectedComponent // ∃ v ∈ K.supp, v ∈ S}

def componentOf (v : {x : V // x ∈ S}) : SelectedComponent L q S d cv :=
  ⟨(F).connectedComponentMk v.val, v.val, (by rfl), v.property⟩

theorem componentOf_iff (v : {x : V // x ∈ S}) (K : SelectedComponent L q S d cv) :
    componentOf L q S d cv v = K ↔ v.val ∈ K.val.supp := by
  rw [K.val.mem_supp_iff v.val]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem component_surj : Function.Surjective (componentOf L q S d cv) := by
  intro K
  obtain ⟨v,hv,hs⟩ := K.property
  exact ⟨⟨v,hs⟩,(componentOf_iff L q S d cv _ K).mpr hv⟩

noncomputable instance : Fintype (SelectedComponent L q S d cv) := by
  classical
  exact Fintype.ofSurjective _ (component_surj L q S d cv)

noncomputable instance : DecidableEq (SelectedComponent L q S d cv) := Classical.decEq _

noncomputable def fibreEquiv (K : SelectedComponent L q S d cv) :
    {v : {x : V // x ∈ S} // componentOf L q S d cv v = K} ≃ K.val.supp := by
  have sel {v : V} (hv : v ∈ K.val.supp) : v ∈ S := by
    obtain ⟨r,hr,hrs⟩ := K.property
    exact TIR3.TricolourCapacity.component_selected L q S d cv K.val hr hrs hv
  exact {
    toFun := fun v => ⟨v.val.val,(componentOf_iff L q S d cv v.val K).mp v.property⟩
    invFun := fun w => ⟨⟨w.val,sel w.property⟩,(componentOf_iff L q S d cv _ K).mpr w.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl }

include hc in
theorem physical_component_pairs
    (bc : Biconn (Adjacent G)) (hS : 2 ≤ S.card)
    (ht : ∀ c (v : {x : V // x ∈ S}), reconstruct S (d c) ≠ singleTrio v.val)
    {s t : V} (hst : s ≠ t) (hend : G.ends q = {s,t}) (b : C)
    (onlyPassage : ∀ (v : {x : V // x ∈ S}) c, c ≠ b →
      q ∉ localActive L (reconstruct S (d c)) v.val)
    (ncol : Fintype.card C = S.card + 1) :
    let comp := componentOf L q S d cv
    let pal := fun v : {x : V // x ∈ S} => totalPal S d cv v.val
    (incidence (row comp pal)).IsTree ∧ ∀ K, (fibre comp K).card = 2 := by
  classical
  intro comp pal
  have overlap {u v : {x : V // x ∈ S}} (he : (H S d cv).Adj u v) :
      ∃ c ∈ pal u, c ∈ pal v := he.2
  have twice (c : C) : ∃ u v, u ≠ v ∧ c ∈ pal u ∧ c ∈ pal v := by
    obtain ⟨u,v,he,hu,hv⟩ := TIR3.PhysicalColours.every_colour_twice L S d hc ht cv
      (TIR2.AM13.Compression.biconn_iff_deleteConnected.mp bc) hS c
    exact ⟨u,v,he,by simpa [pal,totalPal,u.property] using hu,
      by simpa [pal,totalPal,v.property] using hv⟩
  have colours : Fintype.card C = Fintype.card {x : V // x ∈ S} + 1 := by
    simpa [Fintype.card_coe] using ncol
  apply all_components_pairs (H S d cv) (connected_palette_graph L S d cv hc bc
    (card_pos.mp (by omega))) (connected_palette_after_delete L S d cv hc bc hS)
    comp (component_surj L q S d cv) pal overlap twice colours
  intro K
  obtain ⟨r, hr, hrs⟩ := K.property
  letI : Fintype K.val.supp := Fintype.ofFinite _
  have hcard : (fibre comp K).card = Fintype.card K.val.supp := by
    have hh : Fintype.card {v : {x : V // x ∈ S} // comp v = K} = (fibre comp K).card :=
      Fintype.card_of_subtype _ (fun v => by simp [fibre])
    exact hh.symm.trans (Fintype.card_congr (fibreEquiv L q S d cv K))
  let pK := fun w : K.val.supp => palette (colour S d cv
    ⟨w.val,TIR3.TricolourCapacity.component_selected L q S d cv K.val hr hrs w.property⟩)
  have he : row comp pal K = (univ : Finset K.val.supp).biUnion pK := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,hp⟩ := mem_biUnion.mp hx
      have hvK : v.val ∈ K.val.supp :=
        (componentOf_iff L q S d cv v K).mp (mem_filter.mp hv).2
      exact mem_biUnion.mpr ⟨⟨v.val,hvK⟩,mem_univ _,by simpa [pK,pal,totalPal,v.property] using hp⟩
    · intro hx
      obtain ⟨w,_,hp⟩ := mem_biUnion.mp hx
      let v : {x : V // x ∈ S} :=
        ⟨w.val,TIR3.TricolourCapacity.component_selected L q S d cv K.val hr hrs w.property⟩
      exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,
        (componentOf_iff L q S d cv v K).mpr w.property⟩,
        by simpa [pK,pal,totalPal,v.property,v] using hp⟩
  have bound := TIR3.TricolourCapacity.component_capacity L q S d cv hc
    (TIR3.OpeningColour.singleton_from_passage L q S d cv b onlyPassage)
    bc hst hend K.val hr hrs
  rw [he,hcard]
  change (univ.biUnion pK).card ≤ (if Fintype.card K.val.supp = 1 then 2 else if Fintype.card K.val.supp = 2 then 3 else Fintype.card K.val.supp) at bound
  unfold allowance
  split_ifs at bound ⊢ <;> first | exact bound | omega

end TIR3.PhysicalPalettePairs

#print axioms TIR3.PhysicalPalettePairs.physical_component_pairs
