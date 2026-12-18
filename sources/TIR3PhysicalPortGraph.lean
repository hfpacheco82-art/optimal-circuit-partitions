import TIR3PhysicalColours
import TIR3PaletteLocalBridge
import AM13CompressionCatalogue

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13 TIR2.CP07.V99
namespace TIR3.PhysicalPortGraph
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

theorem endpoints_eq {e : E} {u v : V}
    (huv : u ≠ v) (hu : u ∈ G.ends e) (hv : v ∈ G.ends e) :
    G.ends e = {u,v} := by
  symm
  exact eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩)
    (by simp [G.loopless, huv])

noncomputable def other (v : V) (i : Fin 3) : V :=
  (TIR3.PhysicalColours.second_end (TIR3.PhysicalColours.port_ends L v i)).choose

theorem other_spec (v : V) (i : Fin 3) :
    other L v i ∈ G.ends (L.port v i) ∧ other L v i ≠ v :=
  (TIR3.PhysicalColours.second_end (TIR3.PhysicalColours.port_ends L v i)).choose_spec

theorem port_ends_exact (v : V) (i : Fin 3) :
    G.ends (L.port v i) = {v, other L v i} :=
  endpoints_eq (other_spec L v i).2.symm (TIR3.PhysicalColours.port_ends L v i)
    (other_spec L v i).1

theorem other_injective (v : V) : Function.Injective (other L v) := by
  intro i j h
  apply (L.port v).injective
  apply G.simple
  rw [port_ends_exact L v i, port_ends_exact L v j, h]

def physical (G : Network V E) (keep : E → Prop) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, keep e ∧ G.ends e = {u,v}
  symm := by
    rintro u v ⟨hne,e,he,hend⟩
    exact ⟨hne.symm,e,he,by rwa [pair_comm]⟩
  loopless := fun _ h => h.1 rfl

theorem physical_le (keep : E → Prop) : physical G keep ≤ physical G (fun _ => True) :=
  fun _ _ h => ⟨h.1, h.2.imp fun _ he => ⟨trivial, he.2⟩⟩

theorem physical_neighbor_iff (keep : E → Prop) (v w : V) :
    (physical G keep).Adj v w ↔ ∃ i : Fin 3, keep (L.port v i) ∧ other L v i = w := by
  constructor
  · rintro ⟨hne,e,he,hend⟩
    have hv : v ∈ G.ends e := by simp [hend]
    obtain ⟨i,hi⟩ := port_onto L v e ((mem_ports G v e).mpr hv)
    refine ⟨i,hi ▸ he,?_⟩
    have hm : other L v i ∈ G.ends e := hi ▸ (other_spec L v i).1
    rw [hend] at hm
    simpa [(other_spec L v i).2] using hm
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(other_spec L v i).2.symm,L.port v i,hi,port_ends_exact L v i⟩

theorem physical_degree (keep : E → Prop) [DecidablePred keep]
    [DecidableRel (physical G keep).Adj] (v : V) :
    (physical G keep).degree v = ((univ : Finset (Fin 3)).filter fun i => keep (L.port v i)).card := by
  let portsKept : Finset (Fin 3) := univ.filter fun i => keep (L.port v i)
  have he : portsKept.image (other L v) = (physical G keep).neighborFinset v := by
    ext w
    rw [(physical G keep).mem_neighborFinset v w, physical_neighbor_iff L keep v w]
    simp [portsKept]
  rw [← (physical G keep).card_neighborFinset_eq_degree, ← he,
    card_image_of_injective _ (other_injective L v)]

include L in
theorem full_degree [DecidableRel (physical G (fun _ => True)).Adj] (v : V) :
    (physical G (fun _ => True)).degree v = 3 := by
  rw [physical_degree L]
  simp

theorem full_reach_of_link {u v w : V}
    (p : Relation.ReflTransGen (Link (Adjacent G) (fun x => x ≠ w)) u v) :
    (physical G (fun _ => True)).Reachable u v := by
  induction p with
  | refl => exact Reachable.rfl
  | tail _ h ih => exact ih.trans (Adj.reachable ⟨h.2.2.1,h.2.2.2.imp fun e he => ⟨trivial,he⟩⟩)

include L in
theorem full_connected [Nonempty V] (bc : Biconn (Adjacent G)) :
    (physical G (fun _ => True)).Connected := by
  classical
  have hn : 3 < Fintype.card V := by
    let v : V := Classical.choice inferInstance
    have hd := full_degree L v
    have hlt := (physical G (fun _ => True)).degree_lt_card_verts v
    omega
  constructor
  intro u v
  by_cases huv : u = v
  · subst v; exact Reachable.rfl
  · obtain ⟨w, hw⟩ : ∃ w : V, w ∉ ({u,v} : Finset V) := by
      by_contra h
      have hh : (univ : Finset V) ⊆ {u,v} := fun a _ => Classical.byContradiction (fun ha => h ⟨a,ha⟩)
      have H := card_le_card hh
      simp [huv] at H
      omega
    have hwu : u ≠ w := by intro h; exact hw (by simp [← h])
    have hwv : v ≠ w := by intro h; exact hw (by simp [← h])
    exact full_reach_of_link (bc w u v hwu hwv)

end TIR3.PhysicalPortGraph

#print axioms TIR3.PhysicalPortGraph.physical_neighbor_iff
#print axioms TIR3.PhysicalPortGraph.physical_degree
#print axioms TIR3.PhysicalPortGraph.full_degree
#print axioms TIR3.PhysicalPortGraph.full_connected
