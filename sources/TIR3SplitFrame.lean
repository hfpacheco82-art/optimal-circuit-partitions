import TIR3NumberingRoundtrip
import TIR3OriginalPairSeparator

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph TIR3.TricolourGraph TIR3.PhysicalPalettePaths
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.NumberingRoundtrip TIR2.AM13.Tree

namespace TIR3.SplitFrame
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
local notation "F" => J L q S d cv
local notation "K" => SelectedComponent L q S d cv
local notation "comp" => componentOf L q S d cv

theorem pair_fibre (hcard : ∀ k : K, (fibre comp k).card = 2)
    {u v : {x : V // x ∈ S}} (he : (F).Adj u.val v.val)
    (x : {x : V // x ∈ S}) (hx : comp x = comp u) : x = u ∨ x = v := by
  classical
  have huv : u ≠ v := fun h => he.1 (congrArg Subtype.val h)
  have hc : comp v = comp u := Subtype.ext (ConnectedComponent.sound he.symm.reachable)
  have hsub : ({u,v} : Finset {x : V // x ∈ S}) ⊆ fibre comp (comp u) := by
    intro w hw
    rcases mem_insert.mp hw with hh | hh
    · subst w; simp [fibre]
    · have h := mem_singleton.mp hh
      subst w
      exact mem_filter.mpr ⟨mem_univ _,hc⟩
  have e : ({u,v} : Finset {x : V // x ∈ S}) = fibre comp (comp u) :=
    eq_of_subset_of_card_le hsub (by rw [hcard]; simp [huv])
  have hm : x ∈ ({u,v} : Finset {x : V // x ∈ S}) :=
    e.symm ▸ (mem_filter.mpr ⟨mem_univ _,hx⟩ : x ∈ fibre comp (comp u))
  simpa using hm

theorem selected_neighbor (hcard : ∀ k : K, (fibre comp k).card = 2)
    (x : {x : V // x ∈ S}) : ∃ y, (F).Adj x.val y := by
  classical
  let k := comp x
  have hx : x ∈ fibre comp k := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have H := hcard k
  have bp : ((fibre comp k).erase x).card ≠ 0 := by
    have hh := card_erase_of_mem hx
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero bp)
  have hyx : y ≠ x := (mem_erase.mp hy).1
  have hym : comp y = k := (mem_filter.mp (mem_erase.mp hy).2).2
  have hxs : x.val ∈ k.val.supp := (componentOf_iff L q S d cv x k).mp rfl
  have hys : y.val ∈ k.val.supp := (componentOf_iff L q S d cv y k).mp hym
  obtain ⟨z,hxz,_⟩ := TIR3.RootedExploration.adjacent_predecessor
    ((F).induce k.val.supp) k.val.connected_induce_supp
    (v := ⟨x.val,hxs⟩) (r := ⟨y.val,hys⟩)
    (fun h => hyx (Subtype.ext (congrArg Subtype.val h).symm))
  exact ⟨z.val,hxz⟩

noncomputable instance keptDecidable : DecidablePred (keep L q S d cv) := Classical.decPred _
abbrev Kept := {e : E // keep L q S d cv e}

theorem split_frame (bc : Biconn (Adjacent G))
    (hcard : ∀ k : K, (fibre comp k).card = 2)
    (sep : ∀ {u v : V}, (F).Adj u v → ∃ f, f ≠ q ∧ G.ends f = {u,v} ∧ SplitEdge (Adjacent G) u v) :
    ∃ M : SplitSpec (I := Kept L q S d cv) (Adjacent G),
      (∀ i, G.ends i.val = {M.left i,M.right i}) ∧
      (∀ i, (F).Adj (M.left i) (M.right i)) ∧
      (∀ x, x ∈ S ↔ ∃ i, Endpoint M i x) := by
  classical
  have sep' (f : Kept L q S d cv) : ∃ u v, G.ends f.val = {u,v} ∧ SplitEdge (Adjacent G) u v := by
    obtain ⟨u,v,ne,h⟩ := card_eq_two.mp (G.loopless f.val)
    obtain ⟨g,_,_,hp⟩ := sep (show (F).Adj u v from ⟨ne,f.val,f.property,h⟩)
    exact ⟨u,v,h,hp⟩
  obtain ⟨M,ends⟩ := splitSpec_of_edges (fromLabelling L) bc
    (Function.Embedding.subtype (keep L q S d cv)) sep'
  have ends' (i : Kept L q S d cv) : G.ends i.val = {M.left i,M.right i} := ends i
  refine ⟨M,ends,fun i => ⟨M.distinct i,i.val,i.property,ends i⟩,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y,hxy⟩ := selected_neighbor L q S d cv hcard ⟨x,hx⟩
    obtain ⟨_,i,hi,hEnds⟩ := hxy
    refine ⟨⟨i,hi⟩,?_⟩
    have hp : x ∈ G.ends i := by simp [hEnds]
    rw [ends' ⟨i,hi⟩] at hp
    simpa [Endpoint] using hp
  · rintro ⟨i,hi⟩
    apply i.property.2.1
    rw [ends' i]
    simpa [Endpoint] using hi

end TIR3.SplitFrame

#print axioms TIR3.SplitFrame.split_frame
