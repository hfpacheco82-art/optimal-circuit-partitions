import TIR3RootedExploration

namespace TIR3.ExplorationEdges
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def earlier (key : V → ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => key u < key v

def backward (key : V → ℕ) : Finset G.Dart :=
  univ.filter fun d => key d.snd < key d.fst

theorem earlier_card_le_degree (key : V → ℕ) (v : V) :
    (earlier G key v).card ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  exact card_filter_le ..

theorem root_earlier_empty (key : V → ℕ) {r : V}
    (hr : ∀ v, v ≠ r → key r < key v) : earlier G key r = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro u hu
  have hh := (mem_filter.mp hu).2
  by_cases he : u = r
  · subst u; exact (lt_irrefl _) hh
  · exact (not_lt_of_ge (hr u he).le) hh

theorem earlier_card_pos (key : V → ℕ) {r : V}
    (hp : ∀ v, v ≠ r → ∃ u, G.Adj v u ∧ key u < key v) {v : V} (hv : v ≠ r) :
    0 < (earlier G key v).card := by
  obtain ⟨u, h, hlt⟩ := hp v hv
  exact card_pos.mpr ⟨u, mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr h, hlt⟩⟩

/-- Each unoriented edge appears once, with its later endpoint first. -/
theorem backward_card (key : V → ℕ) (hi : Function.Injective key) :
    (backward G key).card = G.edgeFinset.card := by
  classical
  refine card_bij (fun d _ => d.edge) (fun d _ => mem_edgeFinset.mpr d.edge_mem) ?_ ?_
  · intro a ha b hb hab
    obtain (h | h) := (dart_edge_eq_iff a b).mp hab
    · exact h
    · subst a
      have ha' : key b.fst < key b.snd := (mem_filter.mp ha).2
      have hb' : key b.snd < key b.fst := (mem_filter.mp hb).2
      omega
  · intro edge hedge
    obtain ⟨a,b⟩ := edge
    let d : G.Dart := ⟨(a,b), mem_edgeFinset.mp hedge⟩
    have hne : key d.snd ≠ key d.fst := fun h => d.snd_ne_fst (hi h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨d, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    · exact ⟨d.symm, mem_filter.mpr ⟨mem_univ _, h⟩, d.edge_symm⟩

theorem earlier_card_fiber (key : V → ℕ) (v : V) :
    ((backward G key).filter fun d => d.fst = v).card = (earlier G key v).card := by
  classical
  refine card_bij' (fun d _ => d.snd) (fun u hu => ⟨(v,u),
    (G.mem_neighborFinset v u).mp (mem_filter.mp hu).1⟩) ?_ ?_ ?_ ?_
  · intro d hd
    have ht := (mem_filter.mp hd).2
    have hlt : key d.snd < key d.fst := (mem_filter.mp (mem_filter.mp hd).1).2
    refine mem_filter.mpr ⟨(G.mem_neighborFinset v d.snd).mpr ?_, ?_⟩
    · rw [← ht]; exact d.adj
    · change key d.snd < key v; rwa [← ht]
  · intro u hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩
  · intro d hd
    exact Dart.ext _ _ (Prod.ext (mem_filter.mp hd).2.symm rfl)
  · intro u hu; rfl

theorem earlier_sum_eq_edges (key : V → ℕ) (hi : Function.Injective key) :
    (∑ v, (earlier G key v).card) = G.edgeFinset.card := by
  classical
  have hf : (backward G key).card =
      ∑ v : V, ((backward G key).filter fun d => d.fst = v).card :=
    card_eq_sum_card_fiberwise (by intro a ha; exact mem_univ a.fst)
  simp_rw [earlier_card_fiber] at hf
  exact hf.symm.trans (backward_card G key hi)

end TIR3.ExplorationEdges

#print axioms TIR3.ExplorationEdges.earlier_sum_eq_edges
#print axioms TIR3.ExplorationEdges.earlier_card_le_degree
#print axioms TIR3.ExplorationEdges.root_earlier_empty
#print axioms TIR3.ExplorationEdges.earlier_card_pos
