import AM11V97QuotientEdges
import AM11V97Path
import AM11V97Witness
import AM11V97ActualRank

open TIR2.V88.Separators TIR2.AM11.V97 TIR2.CP07.V96

namespace CP07V97.AM11
noncomputable section
open Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
local instance retainedFintype {V I : Type*} [Finite V] {adj : V → V → Prop}
    (M : SplitSpec (I := I) adj) : Fintype (Retained M) := Fintype.ofFinite _

variable {J : Type*} [Fintype J] [DecidableEq J] (T : SimpleGraph J)
variable [Fintype T.edgeSet]
variable (hpos : ∀ j, 0 < Fintype.card (Inc T j))
variable (hT : T.Connected) (bridge : ∀ e : T.edgeSet, T.IsBridge e.val)

theorem gluingLeaf_iff (j : J) : GluingLeaf T j ↔ Fintype.card (Inc T j) = 1 := by
  rw [Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨e,he,huniq⟩
    exact ⟨⟨e,he⟩,fun f => Subtype.ext (huniq f.val f.property)⟩
  · rintro ⟨e,he⟩
    exact ⟨e.val,e.property,fun f hf => congrArg Subtype.val (he ⟨f,hf⟩)⟩

theorem assembly_owns_exists (j : J) :
    ∃ x, (assembly T hpos).owns j x := by
  obtain ⟨⟨e,he⟩⟩ := Fintype.card_pos_iff.mp (hpos j)
  exact ⟨ifc T e false,he⟩

theorem witness_leaf_count :
    (leafSides (witnessLabels T hpos hT bridge)).card = Fintype.card (Leaf T) := by
  let L := witnessLabels T hpos hT bridge
  change (leafSides L).card = _
  rw [glued_leaf_count (assembly T hpos) bridge L (assembly_owns_exists T hpos) hT (assembly_cubic T hpos)]
  symm
  rw [Fintype.card_subtype]
  congr 1
  ext j
  simp [gluingLeaf_iff T j]

theorem cubic_biconn_conn {V : Type*} {adj : V → V → Prop}
    (cub : Cubic adj) (irr : Irreflexive adj) (bc : Biconn adj) :
    ∀ x y, Relation.ReflTransGen (fun u v => adj u v ∧ True) x y := by
  intro x y
  obtain ⟨a,b,c,hab,hac,hbc,hn⟩ := cub x
  by_cases ha : a = y
  · have hb : b ≠ y := fun e => hab (ha.trans e.symm)
    have hbx : x ≠ b := fun e => irr x (e.symm ▸ (hn b).mpr (.inr (.inl rfl)))
    exact Relation.ReflTransGen.mono
      (show ∀ u v, Link adj (fun w => w ≠ b) u v → adj u v ∧ True from fun _ _ h => ⟨h.2.2,trivial⟩)
      (bc b x y hbx hb.symm)
  · have hax : x ≠ a := fun e => irr x (e.symm ▸ (hn a).mpr (.inl rfl))
    exact Relation.ReflTransGen.mono
      (show ∀ u v, Link adj (fun w => w ≠ a) u v → adj u v ∧ True from fun _ _ h => ⟨h.2.2,trivial⟩)
      (bc a x y hax (Ne.symm ha))

include hpos hT bridge in
/-- A nonempty incidence tree has an available opening in its assembled
physical network, with no supplied choice of leaf. -/
theorem witness_exists_leaf [Nonempty T.edgeSet] : Nonempty (Leaf T) := by
  let P := assembly T hpos
  let L := witnessLabels T hpos hT bridge
  have full : ∀ (x y : PV T), Relation.ReflTransGen (fun u v => glued P u v ∧ True) x y :=
    cubic_biconn_conn (assembly_cubic T hpos) (glued_irrefl P) (glued_biconn P hT)
  have hc : ∀ x y, Relation.ReflTransGen (enlarged L (fun _ _ => True)) x y := by
    intro x y
    exact reach_lift L (glued_symm P) (fun _ => ⟨trivial,trivial⟩) (full x.orig y.orig) x y rfl rfl
  letI : Nonempty (PV T) := ⟨ifc T (Classical.choice ‹Nonempty T.edgeSet›) false⟩
  have lower := leafSides_card_ge_two L hc
  change 2 ≤ (leafSides (witnessLabels T hpos hT bridge)).card at lower
  rw [witness_leaf_count T hpos hT bridge] at lower
  exact Fintype.card_pos_iff.mp (by omega)

/-- The assembled physical witness attains the bound using exactly the
number of leaves of its own split quotient, identified with the input
tree by the certified quotient equivalence. -/
theorem assembled_attains_cost :
    Fintype.card (PV T) =
      2 * Fintype.card T.edgeSet + 4 * (leafSides (witnessLabels T hpos hT bridge)).card := by
  rw [witness_leaf_count T hpos hT bridge]
  exact assembly_card T

/-- A realization of the same split tree cannot use fewer vertices. In fact
only the edge and leaf counts of that tree are needed for the comparison. -/
theorem fixed_tree_minimum {V I : Type*} [Fintype V] [Fintype I] {adj : V → V → Prop}
    {M : SplitSpec (I := I) adj} (L : SideLabels M)
    (sym : Symmetric adj) (irr : Irreflexive adj) (cub : Cubic adj) (bc : Biconn adj)
    {s t : V} (hs : adj s t) (ho : ∀ i, ¬ Ends (M := M) s t i)
    (edgeCount : Fintype.card I = Fintype.card T.edgeSet)
    (leafCount : (leafSides L).card = Fintype.card (Leaf T)) :
    Fintype.card (PV T) ≤ Fintype.card V := by
  simpa only [assembly_card T,edgeCount,leafCount] using
    actual_v88_vertex_lower L sym irr cub bc hs ho

variable {S K : Type*} [Fintype S] [Fintype K]

/-- Every positive binary rank r admits a concrete path assembly of
2⌈r/4⌉+8 vertices with realizable local effects and exact minimal real
lift rank. The global signed-query contract is still kept separate. -/
theorem optimal_path_cost_for_rank (B : S → K → Bit) (r : Nat) (hr : binaryRowRank B = r)
    (hposr : 0 < r) :
    let m := (r+3)/4
    let T := pathGraph m
    let mp : 0 < m := by omega
    let P := assembly T (path_pos m mp)
    let L := witnessLabels T (path_pos m mp) (path_connected m) (path_bridge m)
    let N := witnessNbr T (path_pos m mp)
    let leaf := firstPathLeaf m mp
    let sym := glued_symm P
    let irr := glued_irrefl P
    let cub := assembly_cubic T (path_pos m mp)
    let bc := glued_biconn P (path_connected m)
    let hs := assembly_opening T (path_pos m mp) leaf
    let ho := opening_unmarked T (path_pos m mp) leaf (path_bridge m)
    Fintype.card (PV T) = 2*m+8 ∧
    ∃ q : Right L,
      let e := openedLabels L sym irr cub bc hs ho q
      let l := e ∘ lft L
      let rr := e ∘ rgt L N sym irr
      let A : S → Marginal K → Prop :=
        occurrenceLift (Fintype.card T.edgeSet)
          (E := fun _ => Retained (assemblySpec T (path_pos m mp) (path_bridge m)))
          (fun _ => l) (fun _ => rr) B
      minRank A = r ∧ ∃ d, Lift A d := by
  let m := (r+3)/4
  have mp : 0 < m := by dsimp [m]; omega
  have hc := path_card_edges m
  have hl := path_card_leaves m mp
  letI : Nonempty (pathGraph m).edgeSet := Fintype.card_pos_iff.mp (by rw [hc]; exact mp)
  dsimp only
  constructor
  · change Fintype.card (PV (pathGraph m)) = 2*m+8
    rw [assembly_card, hc,hl]
  · have cap : (binaryRowRank B+1)/2 ≤ 2*Fintype.card (pathGraph m).edgeSet := by
      rw [hr,hc]
      exact capacity_sufficient r
    obtain ⟨q,h⟩ := actual_split_minRank
      (witnessLabels (pathGraph m) (path_pos m mp) (path_connected m) (path_bridge m))
      (witnessNbr (pathGraph m) (path_pos m mp))
      (glued_symm (assembly (pathGraph m) (path_pos m mp)))
      (glued_irrefl (assembly (pathGraph m) (path_pos m mp)))
      (assembly_cubic (pathGraph m) (path_pos m mp))
      (glued_biconn (assembly (pathGraph m) (path_pos m mp)) (path_connected m))
      (assembly_opening (pathGraph m) (path_pos m mp) (firstPathLeaf m mp))
      (opening_unmarked (pathGraph m) (path_pos m mp) (firstPathLeaf m mp) (path_bridge m)) B cap
    dsimp only at h
    exact ⟨q,h.1.trans hr,h.2⟩

end
end CP07V97.AM11

#print axioms CP07V97.AM11.witness_exists_leaf
#print axioms CP07V97.AM11.assembled_attains_cost
#print axioms CP07V97.AM11.fixed_tree_minimum
#print axioms CP07V97.AM11.optimal_path_cost_for_rank
