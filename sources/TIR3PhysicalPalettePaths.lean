import TIR3PalettePathProjection
import TIR3PhysicalPortGraph

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR3.PhysicalPortGraph TIR3.PalettePathProjection
namespace TIR3.PhysicalPalettePaths
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))

theorem active_nonempty (w : Fin 4 → C) (i : Fin 3) : (active w i).Nonempty := by
  obtain ⟨a,b,c,hab,hac,hbc,hr⟩ := card_eq_three.mp (row_size i)
  have pick (x : Fin 4) (hx : x ∈ row i)
      (h : Odd (((row i).filter fun j => w j = w x).card)) :
      (active w i).Nonempty :=
    ⟨w x,mem_filter.mpr ⟨mem_image_of_mem w hx,h⟩⟩
  by_cases e₁ : w a = w b
  · by_cases e₂ : w a = w c
    · have h : ((row i).filter fun j => w j = w a) = row i := by
        rw [hr]
        simp [Finset.filter_insert,Finset.filter_singleton,← e₁,← e₂]
      exact pick a (by simp [hr]) (by rw [h,row_size]; decide)
    · have e₃ : w b ≠ w c := fun h => e₂ (e₁.trans h)
      exact pick c (by simp [hr]) (by
        simp [hr,Finset.filter_insert,Finset.filter_singleton,e₂,e₃])
  · by_cases e₂ : w a = w c
    · have e₃ : w c ≠ w b := fun h => e₁ (e₂.trans h)
      exact pick b (by simp [hr]) (by
        simp [hr,Finset.filter_insert,Finset.filter_singleton,e₁,e₃])
    · exact pick a (by simp [hr]) (by
        simp [hr,Finset.filter_insert,Finset.filter_singleton,Ne.symm e₁,Ne.symm e₂])

noncomputable def totalPal (v : V) : Finset C :=
  if h : v ∈ S then palette (TIR3.PhysicalColours.localOwner S d cv ⟨v,h⟩)
  else {TIR3.PhysicalColours.owner S d cv (.inr (Quot.mk _ ⟨v,h⟩))}

theorem palette_outside (v : V) (hv : v ∉ S) : ∃ c, totalPal S d cv v = {c} := by
  simp [totalPal,hv]

include hc in
theorem physical_palettes_meet {u v : V} (h : (physical G (fun _ => True)).Adj u v) :
    ∃ c ∈ totalPal S d cv u, c ∈ totalPal S d cv v := by
  obtain ⟨_,e,_,he⟩ := h
  have hu : u ∈ G.ends e := by simp [he]
  have hv : v ∈ G.ends e := by simp [he]
  by_cases us : u ∈ S
  · let U : {v // v ∈ S} := ⟨u,us⟩
    obtain ⟨i,hi⟩ := port_onto L u e ((mem_ports G u e).mpr hu)
    obtain ⟨c,hc'⟩ := active_nonempty (TIR3.PhysicalColours.localOwner S d cv U) i
    refine ⟨c,by simpa [totalPal,us,U] using active_subset _ _ hc',?_⟩
    by_cases vs : v ∈ S
    · let W : {v // v ∈ S} := ⟨v,vs⟩
      obtain ⟨j,hj⟩ := port_onto L v e ((mem_ports G v e).mpr hv)
      have ht := TIR3.PhysicalColours.internal_transfer L S d hc cv U W i j (hi.trans hj.symm)
      rw [ht] at hc'
      simpa [totalPal,vs,W] using active_subset _ _ hc'
    · have ht := TIR3.PhysicalColours.exterior_singleton L S d hc cv U i ⟨v,vs⟩ (hi.symm ▸ hv)
      rw [ht] at hc'
      simpa [totalPal,vs] using hc'
  · by_cases vs : v ∈ S
    · let W : {v // v ∈ S} := ⟨v,vs⟩
      obtain ⟨j,hj⟩ := port_onto L v e ((mem_ports G v e).mpr hv)
      let c := TIR3.PhysicalColours.owner S d cv (.inr (Quot.mk _ ⟨u,us⟩))
      have ht := TIR3.PhysicalColours.exterior_singleton L S d hc cv W j ⟨u,us⟩ (hj.symm ▸ hu)
      have hcm : c ∈ active (TIR3.PhysicalColours.localOwner S d cv W) j := by simp [ht,c]
      exact ⟨c,by simp [totalPal,us,c],by simpa [totalPal,vs,W] using active_subset _ _ hcm⟩
    · have ht : Quot.mk (extAdj G S) ⟨u,us⟩ = Quot.mk _ ⟨v,vs⟩ :=
        Quot.sound ⟨e,hu,hv⟩
      let c := TIR3.PhysicalColours.owner S d cv (.inr (Quot.mk _ ⟨u,us⟩))
      exact ⟨c,by simp [totalPal,us,c],by simp [totalPal,vs,c,ht]⟩

end TIR3.PhysicalPalettePaths

#print axioms TIR3.PhysicalPalettePaths.active_nonempty
#print axioms TIR3.PhysicalPalettePaths.physical_palettes_meet
