import TIR3TricolourGraph
import TIR3SmallPaletteComponents

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph TIR3.TricolourGraph
namespace TIR3.TricolourCapacity
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))
local notation "F" => J L q S d cv

theorem component_selected (K : (F).ConnectedComponent) {r : V}
    (hr : r ∈ K.supp) (hs : r ∈ S) {v : V} (hv : v ∈ K.supp) : v ∈ S := by
  by_cases he : v = r
  · exact he.symm ▸ hs
  · have hn : (⟨v,hv⟩ : K.supp) ≠ ⟨r,hr⟩ := fun h => he (congrArg Subtype.val h)
    obtain ⟨w, hw, _⟩ := TIR3.RootedExploration.adjacent_predecessor
      ((F).induce K.supp) K.connected_induce_supp hn
    exact (J_adj_selected L q S d cv hw).1

theorem supported_degree_eq [DecidableRel (F).Adj] (K : (F).ConnectedComponent)
    [Fintype K.supp] (v : K.supp) :
    ((F).induce K.supp).degree v = (F).degree v.val := by
  simp only [← card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact {
    toFun := fun w => ⟨w.val.val, w.property⟩
    invFun := fun w => ⟨⟨w.val,(K.mem_supp_congr_adj w.property).mp v.property⟩,w.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl }

include hc in
theorem deg_zero_palette [DecidableRel (F).Adj]
    (ho : ∀ (v : {x : V // x ∈ S}) (i : Fin 3),
      L.port v.val i = q → (active (colour S d cv v) i).card ≤ 1)
    (v : {x : V // x ∈ S}) (h : (F).degree v.val = 0) :
    (palette (colour S d cv v)).card ≤ 2 := by
  have hc₃ := colour_degree_small L q S d cv hc ho v (by omega)
  by_contra! h₂
  have he : (palette (colour S d cv v)).card = 3 := by omega
  obtain ⟨i,hi⟩ := triple_port _ he
  rw [J_degree L q S d cv hc ho v] at h
  have hn : 0 < ((univ : Finset (Fin 3)).filter fun i =>
      (active (colour S d cv v) i).card = 3).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by rwa [hi]⟩⟩
  omega

include hc in
theorem component_capacity
    (ho : ∀ (v : {x : V // x ∈ S}) (i : Fin 3),
      L.port v.val i = q → (active (colour S d cv v) i).card ≤ 1)
    (bc : Biconn (Adjacent G)) {s t : V} (hst : s ≠ t) (hend : G.ends q = {s,t})
    (K : (F).ConnectedComponent) [Fintype K.supp]
    {r : V} (hr : r ∈ K.supp) (hs : r ∈ S) :
    let pal (v : K.supp) := palette (colour S d cv
        ⟨v.val,component_selected L q S d cv K hr hs v.property⟩)
    let b := Fintype.card K.supp
    ((univ : Finset K.supp).biUnion pal).card ≤ if b = 1 then 2 else if b = 2 then 3 else b := by
  classical
  intro pal b
  let D := (F).induce K.supp
  let asSel (v : K.supp) : {x : V // x ∈ S} :=
    ⟨v.val,component_selected L q S d cv K hr hs v.property⟩
  letI : Nonempty V := ⟨r⟩
  have hconn : D.Connected := K.connected_induce_supp
  have hb : 1 ≤ b := Fintype.card_pos_iff.mpr ⟨⟨r,hr⟩⟩
  have hdegree (v : K.supp) : D.degree v = (F).degree v.val :=
    supported_degree_eq L q S d cv K v
  have hsub (v : K.supp) : D.degree v ≤ 3 := by
    rw [hdegree]; exact J_degree_le_three L q S d cv _
  have small (v : K.supp) (hv : D.degree v ≤ 2) : (pal v).card ≤ 3 :=
    colour_degree_small L q S d cv hc ho (asSel v) ((hdegree v) ▸ hv)
  have size4 (v : K.supp) : (pal v).card ≤ 4 := by
    have hh := card_image_le (s := (univ : Finset (Fin 4))) (f := colour S d cv (asSel v))
    simpa [pal,palette,asSel] using hh
  have neighbour (u v : K.supp) (h : D.Adj u v) :
      ∃ i : Fin 3, keep L q S d cv (L.port u.val i) ∧ other L u.val i = v.val :=
    (physical_neighbor_iff L (keep L q S d cv) u.val v.val).mp h
  let port (u v : K.supp) : Fin 3 := if h : D.Adj u v then (neighbour u v h).choose else 0
  have ps {u v : K.supp} (h : D.Adj u v) :
      keep L q S d cv (L.port u.val (port u v)) ∧ other L u.val (port u v) = v.val := by
    simpa [port,h] using (neighbour u v h).choose_spec
  let label (u v : K.supp) := active (colour S d cv (asSel u)) (port u v)
  have lab {u v : K.supp} (h : D.Adj u v) :
      (label u v).card = 3 ∧ label u v ⊆ pal u ∧ label u v ⊆ pal v := by
    have hkeep := (ps h).1
    have hends : v.val ∈ G.ends (L.port u.val (port u v)) :=
      (ps h).2 ▸ (other_spec L u.val (port u v)).1
    obtain ⟨j,hj⟩ := port_onto L v.val _ ((mem_ports G _ _).mpr hends)
    have hEq : label u v = active (colour S d cv (asSel v)) j :=
      TIR3.PhysicalColours.internal_transfer L S d hc cv (asSel u) (asSel v) (port u v) j hj.symm
    refine ⟨(degree_triples L q S d cv hc ho (asSel u) (port u v)).mp hkeep,
      active_subset _ _,?_⟩
    rw [hEq]; exact active_subset _ _
  have cover {u v w : K.supp} (_ : D.degree u = 3)
      (hv : D.Adj u v) (hw : D.Adj u w) (hne : v ≠ w) :
      pal u ⊆ label u v ∪ label u w := by
    by_cases h4 : (pal u).card = 4
    · have hports : port u v ≠ port u w := by
        intro he
        exact hne (Subtype.ext ((ps hv).2.symm.trans ((congrArg (other L u.val) he).trans (ps hw).2)))
      exact TIR3.PaletteLocalBridge.four_colour_cover _ h4 hports
    · obtain ⟨h3, hsubv, _⟩ := lab hv
      have hh := size4 u
      have eq := eq_of_subset_of_card_le hsubv (by omega)
      exact eq ▸ subset_union_left
  by_cases hb1 : b = 1
  · rw [if_pos hb1]
    apply TIR3.SmallPaletteComponents.singleton_component D hb1 pal
    intro v hv
    exact deg_zero_palette L q S d cv hc ho (asSel v) ((hdegree v) ▸ hv)
  · rw [if_neg hb1]
    by_cases hb2 : b = 2
    · rw [if_pos hb2]
      exact TIR3.SmallPaletteComponents.pair_component D hconn hb2 pal label small lab
    · rw [if_neg hb2]
      have hG := full_connected L bc
      have hOpen : (physical G (fun _ => True)).Adj s t := ⟨hst,q,trivial,hend⟩
      obtain ⟨v, hv, hlt⟩ := TIR3.PaletteLocalBridge.component_has_degree_drop
        (physical G (fun _ => True)) F hG (J_le L q S d cv) K.out hOpen
        (J_not_open L q S d cv hend)
      have hV : v ∈ K.supp := (K.mem_supp_iff v).mpr
        ((ConnectedComponent.sound hv).symm.trans K.out_eq)
      have hd := full_degree L v
      have hnc : ∃ v : K.supp, D.degree v ≤ 2 := ⟨⟨v,hV⟩,by
        rw [hdegree]; change (F).degree v ≤ 2; omega⟩
      exact TIR3.AbstractPaletteCapacity.large_component D hconn
        (show 3 ≤ b by omega) hsub hnc pal label small size4 lab cover

end TIR3.TricolourCapacity

#print axioms TIR3.TricolourCapacity.component_selected
#print axioms TIR3.TricolourCapacity.supported_degree_eq
#print axioms TIR3.TricolourCapacity.deg_zero_palette
#print axioms TIR3.TricolourCapacity.component_capacity
