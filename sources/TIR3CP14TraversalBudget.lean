import TIR3CP14TraversalBridge
import TIR3CP14ScanBudget

open scoped BigOperators
open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators

namespace TIR3.CP14TraversalBridge
open TIR3.CP14Traversal
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E}

def allowedWithout (u v : V) : Finset V :=
  Finset.univ.filter (fun x => x ≠ u ∧ x ≠ v)

def CorrectDeletionTrace (N : Numbering (adj := Adjacent G)) (u v : V) (t : State V) : Prop :=
  ∃ r ∈ allowedWithout u v, ∃ tr,
    Trace (fun x => physicalNeighbors N x ∩ allowedWithout u v) (initial r) tr t ∧
    t.scanned = t.seen ∧ tr.Nodup ∧ tr.length ≤ Fintype.card V ∧
    (SplitEdge (Adjacent G) u v ↔ ¬ allowedWithout u v ⊆ t.scanned)

/-- One verified endpoint deletion test per edge, with the aggregate
adjacency-read bound of the remark after §8.5. The bound is in the
adjacency-list operation model, not machine runtime. -/
theorem all_edge_tests_budget (N : Numbering (adj := Adjacent G)) :
    ∃ (u v : E → V) (out : E → State V),
      (∀ e, G.ends e = {u e,v e} ∧ CorrectDeletionTrace N (u e) (v e) (out e)) ∧
      2 * (∑ e : E, (∑ x ∈ (out e).scanned, (ports G x).card)) ≤
        9 * Fintype.card V * Fintype.card V := by
  classical
  have ends (e : E) : ∃ u v, u ≠ v ∧ G.ends e = {u,v} :=
    Finset.card_eq_two.mp (G.loopless e)
  choose u v huv hends using ends
  have he (e : E) : ∃ t, CorrectDeletionTrace N (u e) (v e) t := by
    obtain ⟨r,hr,tr,t,htrace,hstate,hnodup,hlen,hcrit⟩ :=
      separator_deletion_scan N ⟨huv e,e,hends e⟩
    exact ⟨t,r,hr,tr,htrace,hstate,hnodup,hlen,hcrit⟩
  choose out hout using he
  exact ⟨u,v,out,fun e => ⟨hends e,hout e⟩,
    TIR3.CP14ScanBudget.network_adjacency_reads_le G Finset.univ (fun e => (out e).scanned)⟩

end TIR3.CP14TraversalBridge

#print axioms TIR3.CP14TraversalBridge.all_edge_tests_budget
