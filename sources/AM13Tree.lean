import AM11V97StandardWitness
import AM11V97StandardCost
import AM11V97Path

open TIR2.V88.Separators TIR2.AM11.V97 TIR2.CP07.V96 TIR2.Amigo05.V70
open CP07V97.AM11
open scoped BigOperators
open Classical

namespace TIR2.AM13.Tree
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] (T : SimpleGraph J)
variable [Fintype T.edgeSet]

/-- Every nontrivial finite tree has at least two leaf sides. -/
theorem leaves_ge_two (ht : T.IsTree) (hm : 0 < Fintype.card T.edgeSet) :
    2 ≤ Fintype.card (Leaf T) := by
  classical
  letI : DecidableRel T.Adj := Classical.decRel _
  let b (j : J) : ℕ := if Fintype.card (Inc T j) = 1 then 1 else 0
  have hp := incidences_positive_connected T ht.isConnected hm
  have heach (j : J) : 2 ≤ T.degree j + b j := by
    rw [← incidence_card_standard T j]
    have h := hp j
    by_cases q : Fintype.card (Inc T j) = 1 <;> simp [b,q] <;> omega
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ => heach j)
  rw [Finset.sum_add_distrib,T.sum_degrees_eq_twice_card_edges] at sum
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
  have hh : (@SimpleGraph.edgeFinset J T T.fintypeEdgeSet).card = Fintype.card T.edgeSet :=
    (@SimpleGraph.edgeFinset_card J T T.fintypeEdgeSet).trans
      (@Fintype.card_congr T.edgeSet T.edgeSet T.fintypeEdgeSet _ (Equiv.refl T.edgeSet))
  have hs' : Fintype.card J * 2 ≤ 2 * Fintype.card T.edgeSet + ∑ j, b j :=
    sum.trans_eq (congrArg (fun x => 2 * x + ∑ j, b j) hh)
  have hc : Fintype.card T.edgeSet + 1 = Fintype.card J := by
    exact (congrArg (fun x : Nat => x+1) (@SimpleGraph.edgeFinset_card J T _)).symm.trans ht.card_edgeFinset
  have hleaves : (∑ j, b j) = Fintype.card (Leaf T) := by
    change (∑ j : J, if Fintype.card (Inc T j) = 1 then 1 else 0) = Fintype.card (Leaf T)
    rw [← Finset.card_filter, Fintype.card_subtype]
  omega

/-- The order bound is for the prescribed separator mechanism, not a
claim about arbitrary occurrence-system realizations. -/
theorem minimum_in_mechanism {V I : Type*} [Fintype V] [Fintype I] {adj : V → V → Prop}
    {M : SplitSpec (I := I) adj} (L : SideLabels M)
    (sym : Symmetric adj) (irr : Irreflexive adj) (cub : Cubic adj) (bc : Biconn adj)
    {s t : V} (hs : adj s t) (ho : ∀ i, ¬ Ends (M := M) s t i)
    (edgeCount : Fintype.card I = Fintype.card T.edgeSet)
    (leafCount : (leafSides L).card = Fintype.card (Leaf T)) :
    2 * Fintype.card T.edgeSet + 4 * Fintype.card (Leaf T) ≤ Fintype.card V := by
  exact (assembly_card T).symm ▸ fixed_tree_minimum T L sym irr cub bc hs ho edgeCount leafCount

theorem path_isTree (m : ℕ) : (pathGraph m).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨path_connected m,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,path_card_edges,Fintype.card_fin]

/-- The final conjunction provides the full difference spectrum on the
physical path assembly, rather than only abstract effects or rank. -/
theorem all_even_constructed (m : ℕ) (hm : 0 < m) :
    ∃ (pos : ∀ j, 0 < Fintype.card (Inc (pathGraph m) j))
      (hb : ∀ e : (pathGraph m).edgeSet, (pathGraph m).IsBridge e.val)
      (l : Leaf (pathGraph m)),
      let T := pathGraph m
      let L := witnessLabels T pos (path_connected m) hb
      let N := witnessNbr T pos
      let s : PV T := .inr (l,1)
      let t : PV T := .inr (l,2)
      let sym := glued_symm (assembly T pos)
      Fintype.card (PV T) = 2*m+8 ∧
      (∀ c : AllIndex L, MinimalOpen N (Enabled s t) (allColumn N sym c)) ∧
      (∀ v j, ∃! c : AllIndex L, hasPoint (allColumn N sym c v) j = true) ∧
      Fintype.card (AllIndex L) = Fintype.card (PV T) + 1 ∧
      (∃ (j k : Fin 3) (q : Right L),
        N.nbr s j = t ∧ N.nbr t k = s ∧
        (∀ c : AllIndex L, flagAt (allColumn N sym c s) j = true ↔ c = rightIndex L q) ∧
        (∀ c : AllIndex L, flagAt (allColumn N sym c t) k = true ↔ c = rightIndex L q) ∧
        (∀ d : ℤ, (∃ H, literalClosedEffect L N sym q H = d) ↔
          -(2 * (m : ℤ)) ≤ d ∧ d ≤ 2 * (m : ℤ))) := by
  have hp : 0 < Fintype.card (pathGraph m).edgeSet := by rw [path_card_edges]; exact hm
  obtain ⟨pos,hb,l,Hc,_,Hmin,Hpart,Hnum,_,_,j,k,q,hj,hk,hL,hR,heff,_⟩ :=
    standard_tree_witness (pathGraph m) (path_isTree m) hp
  refine ⟨pos,hb,l,?_,Hmin,Hpart,Hnum,j,k,q,hj,hk,hL,hR,?_⟩
  · simpa only [path_card_edges,path_card_leaves m hm] using Hc
  · simpa only [path_card_edges] using heff

theorem path_order_minimum {V I : Type*} [Fintype V] [Fintype I] {adj : V → V → Prop}
    {M : SplitSpec (I := I) adj} (L : SideLabels M)
    (sym : Symmetric adj) (irr : Irreflexive adj) (cub : Cubic adj) (bc : Biconn adj)
    {s t : V} (hs : adj s t) (ho : ∀ i, ¬ Ends (M := M) s t i)
    (ht : T.IsTree) (hm : 0 < Fintype.card T.edgeSet)
    (edgeCount : Fintype.card I = Fintype.card T.edgeSet)
    (leafCount : (leafSides L).card = Fintype.card (Leaf T)) :
    2 * Fintype.card I + 8 ≤ Fintype.card V := by
  have h := minimum_in_mechanism T L sym irr cub bc hs ho edgeCount leafCount
  have hl := leaves_ge_two T ht hm
  omega

#print axioms leaves_ge_two
#print axioms TIR2.AM11.V97.standard_tree_witness
#print axioms minimum_in_mechanism
#print axioms all_even_constructed
#print axioms path_order_minimum
end
end TIR2.AM13.Tree
