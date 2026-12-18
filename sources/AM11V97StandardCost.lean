import AM11V97StandardTree
import AM11V97Attainment

open TIR2.V88.Separators TIR2.AM11.V97 TIR2.CP07.V96

namespace CP07V97.AM11
noncomputable section
open Classical

variable {J : Type*} [Fintype J] [DecidableEq J] (T : SimpleGraph J)
variable [Fintype T.edgeSet]

/-- Every nontrivial ordinary finite tree has a physical witness attaining
the vertex lower bound for its actual split quotient. The opening exists
and its split partition consists of minimal original columns. -/
theorem standard_tree_attainment (ht : T.IsTree) (hm : 0 < Fintype.card T.edgeSet) :
    ∃ (hpos : ∀ j, 0 < Fintype.card (Inc T j)) (hc : T.Connected)
      (hb : ∀ e : T.edgeSet, T.IsBridge e.val) (l : Leaf T),
      let L := witnessLabels T hpos hc hb
      let N := witnessNbr T hpos
      let A := Enabled (.inr (l,1) : PV T) (.inr (l,2))
      let sym := glued_symm (assembly T hpos)
      Fintype.card (PV T) = 2*Fintype.card T.edgeSet + 4*(leafSides L).card ∧
      (leafSides L).card = Fintype.card (Leaf T) ∧
      (∀ c : AllIndex L, MinimalOpen N A (allColumn N sym c)) ∧
      (∀ v j, ∃! c : AllIndex L, hasPoint (allColumn N sym c v) j = true) ∧
      Fintype.card (AllIndex L) = Fintype.card (PV T) + 1 := by
  obtain ⟨hc,hb,hpos,⟨l⟩⟩ := standard_tree_normalization T ht hm
  exact ⟨hpos,hc,hb,l,assembled_attains_cost T hpos hc hb,
    witness_leaf_count T hpos hc hb,witness_minimal_partition T hpos hc hb l⟩

end
end CP07V97.AM11

#print axioms CP07V97.AM11.standard_tree_attainment
