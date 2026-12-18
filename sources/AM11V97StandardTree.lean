import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import AM11V97Layouts

namespace TIR2.AM11.V97
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J] (T : SimpleGraph J)
variable [eF : Fintype T.edgeSet]

/-- The incidence labels used for rings count the usual finite graph degree. -/
theorem incidence_card_standard [DecidableRel T.Adj] (j : J) :
    Fintype.card (Inc T j) = T.degree j := by
  let f : Inc T j ≃ T.incidenceSet j :=
    ⟨fun e => ⟨e.val.val,(SimpleGraph.edge_mem_incidenceSet_iff T).mpr e.property⟩,
      fun e => ⟨⟨e.val,e.property.1⟩,(SimpleGraph.edge_mem_incidenceSet_iff T).mp e.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr f).trans (T.card_incidenceSet_eq_degree j)

theorem incidences_positive_connected (ht : T.Connected) (hm : 0 < Fintype.card T.edgeSet) :
    ∀ j, 0 < Fintype.card (Inc T j) := by
  classical
  intro j
  let e : T.edgeSet := Classical.choice (Fintype.card_pos_iff.mp hm)
  obtain ⟨x,y,h⟩ : ∃ x y : J, e.val = s(x,y) := Sym2.ind (fun u v => ⟨u,v,rfl⟩) e.val
  have he : T.Adj x y := by simpa [h] using e.property
  have pair (x y : J) (h : T.Adj x y) : Nonempty (Inc T x) :=
    ⟨⟨⟨s(x,y),(SimpleGraph.mem_edgeSet T).mpr h⟩,Sym2.mem_mk_left _ _⟩⟩
  apply Fintype.card_pos_iff.mpr
  obtain ⟨w⟩ := ht j x
  cases w with
  | nil => exact pair _ _ he
  | cons h => exact pair _ _ h

theorem standard_tree_normalization (ht : T.IsTree) (hm : 0 < Fintype.card T.edgeSet) :
    T.Connected ∧ (∀ e : T.edgeSet, T.IsBridge e.val) ∧
    (∀ j, 0 < Fintype.card (Inc T j)) ∧ Nonempty (Leaf T) := by
  classical
  letI : DecidableRel T.Adj := Classical.decRel _
  have hp := incidences_positive_connected T ht.isConnected hm
  refine ⟨ht.isConnected,fun e => (SimpleGraph.isAcyclic_iff_forall_edge_isBridge.mp ht.IsAcyclic) e.property,
    hp,?_⟩
  by_contra hn
  have hge (j : J) : 2 ≤ T.degree j := by
    rw [← incidence_card_standard T j]
    have hne : Fintype.card (Inc T j) ≠ 1 := fun h => hn ⟨⟨j,h⟩⟩
    have H := hp j
    omega
  have hd := T.sum_degrees_eq_twice_card_edges
  have hc := ht.card_edgeFinset
  have HH : (∑ _j : J, (2:ℕ)) ≤ ∑ j : J, T.degree j :=
    Finset.sum_le_sum (fun j _ => hge j)
  rw [hd] at HH
  simp only [Finset.sum_const,Finset.card_univ] at HH
  change Fintype.card J * 2 ≤ _ at HH
  have HH' : Fintype.card J * 2 ≤ 2 * Fintype.card T.edgeSet :=
    HH.trans_eq (congrArg (fun x : Nat => 2 * x) ((@SimpleGraph.edgeFinset_card J T T.fintypeEdgeSet).trans
      (@Fintype.card_congr T.edgeSet T.edgeSet T.fintypeEdgeSet eF (Equiv.refl T.edgeSet))))
  have HC : Fintype.card T.edgeSet + 1 = Fintype.card J := by
    exact (congrArg (fun x : Nat => x+1) (@SimpleGraph.edgeFinset_card J T _)).symm.trans hc
  omega

#print axioms standard_tree_normalization
end
end TIR2.AM11.V97
