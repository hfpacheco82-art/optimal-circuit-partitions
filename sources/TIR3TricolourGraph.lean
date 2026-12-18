import TIR3PhysicalPortGraph
import TIR3AbstractPaletteCapacity

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR3.PhysicalPortGraph
namespace TIR3.TricolourGraph
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))

noncomputable abbrev colour (v : {x : V // x ∈ S}) := TIR3.PhysicalColours.localOwner S d cv v

def keep (e : E) : Prop :=
  e ≠ q ∧ G.ends e ⊆ S ∧ ∃ (v : {x : V // x ∈ S}) (i : Fin 3),
    L.port v.val i = e ∧ (active (colour S d cv v) i).card = 3

abbrev J : SimpleGraph V := physical G (keep L q S d cv)

theorem J_le : J L q S d cv ≤ physical G (fun _ => True) :=
  physical_le (keep L q S d cv)

theorem J_not_open {s t : V} (hend : G.ends q = {s,t}) :
    ¬ (J L q S d cv).Adj s t := by
  rintro ⟨_, e, he, he'⟩
  exact he.1 (G.simple (he'.trans hend.symm))

theorem J_adj_selected {u v : V} (h : (J L q S d cv).Adj u v) : u ∈ S ∧ v ∈ S := by
  obtain ⟨_,e,he,hend⟩ := h
  exact ⟨he.2.1 (by simp [hend]), he.2.1 (by simp [hend])⟩

include hc in
theorem degree_triples (opening_singleton : ∀ (v : {x : V // x ∈ S}) (i : Fin 3),
      L.port v.val i = q → (active (colour S d cv v) i).card ≤ 1)
    (v : {x : V // x ∈ S}) (i : Fin 3) :
    keep L q S d cv (L.port v.val i) ↔ (active (colour S d cv v) i).card = 3 := by
  constructor
  · rintro ⟨_,_,u,j,he,hj⟩
    rwa [TIR3.PhysicalColours.internal_transfer L S d hc cv u v j i he] at hj
  · intro htri
    have hne : L.port v.val i ≠ q := by
      intro he
      have h := opening_singleton v i he
      omega
    have ho : other L v.val i ∈ S := by
      by_contra hn
      have hs := TIR3.PhysicalColours.exterior_singleton L S d hc cv v i
        ⟨other L v.val i,hn⟩ (other_spec L v.val i).1
      rw [hs,card_singleton] at htri
      omega
    refine ⟨hne,?_,v,i,rfl,htri⟩
    rw [port_ends_exact]
    exact insert_subset_iff.mpr ⟨v.property,singleton_subset_iff.mpr ho⟩

include hc in
theorem J_degree (opening_singleton : ∀ (v : {x : V // x ∈ S}) (i : Fin 3),
      L.port v.val i = q → (active (colour S d cv v) i).card ≤ 1)
    [DecidableRel (J L q S d cv).Adj] (v : {x : V // x ∈ S}) :
    (J L q S d cv).degree v.val =
      ((univ : Finset (Fin 3)).filter fun i => (active (colour S d cv v) i).card = 3).card := by
  letI : DecidablePred (keep L q S d cv) := Classical.decPred _
  change (physical G (keep L q S d cv)).degree v.val = _
  rw [physical_degree L]
  congr 1
  ext i
  simp [degree_triples L q S d cv hc opening_singleton v i]

theorem J_degree_le_three [DecidableRel (J L q S d cv).Adj] (v : V) :
    (J L q S d cv).degree v ≤ 3 := by
  letI : DecidablePred (keep L q S d cv) := Classical.decPred _
  change (physical G (keep L q S d cv)).degree v ≤ 3
  rw [physical_degree L]
  exact ((card_filter_le _ _).trans (by simp))

include hc in
theorem colour_degree_small [DecidableRel (J L q S d cv).Adj]
    (opening_singleton : ∀ (v : {x : V // x ∈ S}) (i : Fin 3),
      L.port v.val i = q → (active (colour S d cv v) i).card ≤ 1)
    (v : {x : V // x ∈ S}) (h : (J L q S d cv).degree v.val ≤ 2) :
    (palette (colour S d cv v)).card ≤ 3 := by
  have hp := card_image_le (s := (univ : Finset (Fin 4))) (f := colour S d cv v)
  change (palette (colour S d cv v)).card ≤ _ at hp
  simp only [card_univ, Fintype.card_fin] at hp
  by_contra! hbad
  have hfour : (palette (colour S d cv v)).card = 4 := by omega
  rw [J_degree L q S d cv hc opening_singleton v] at h
  have ht (i : Fin 3) : (active (colour S d cv v) i).card = 3 :=
    TIR3.PaletteLocalBridge.four_colour_active_card _ hfour _
  simp [ht] at h

end TIR3.TricolourGraph

#print axioms TIR3.TricolourGraph.degree_triples
#print axioms TIR3.TricolourGraph.J_degree
#print axioms TIR3.TricolourGraph.J_degree_le_three
#print axioms TIR3.TricolourGraph.colour_degree_small
