import AM11V97Quotient
import AM11V97LeafCount

open TIR2.V88.Separators TIR2.AM11.V97

namespace CP07V97.AM11
noncomputable section
open Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V J : Type*} {T : SimpleGraph J} (P : Cells (V := V) T)
variable (bridge : ∀ e : T.edgeSet, T.IsBridge e.val)
variable (L : SideLabels (gluedSplitSpec P bridge))
variable (hne : ∀ j, ∃ x, P.owns j x) (hT : T.Connected) (cub : Cubic (glued P))

include hT cub in
theorem interface_bits_of_cell (e : T.edgeSet) (j : J) (t : Bool)
    (hj : j ∈ (e : Sym2 J)) (ht : cellBits P bridge L hne j e = t) :
    (bridgeCopy L e t).bits = cellBits P bridge L hne j := by
  let c := bridgeCopy L e t
  funext f
  by_cases hf : f = e
  · subst f
    simpa [c] using ht.symm
  · have ne : ¬ Endpoint (gluedSplitSpec P bridge) f c.orig := by
      intro he
      exact hf ((gluedSplitSpec P bridge).disjoint f e c.orig he (.inl rfl))
    exact (c.fixed f ne).trans
      (cellBits_of_owned P bridge L hne hT cub f (P.interface_owns e false j hj) ne).symm

include hT cub in
theorem bridge_bits_has_cell (e : T.edgeSet) (t : Bool) :
    ∃ j, j ∈ (e : Sym2 J) ∧ (bridgeCopy L e t).bits = cellBits P bridge L hne j := by
  obtain ⟨j,hj,hb⟩ := copy_bits_owned_cell P bridge L hne hT cub (bridgeCopy L e t)
  exact ⟨j,P.interface_side e false j hj,hb⟩

include bridge in
theorem edge_cut_of_ends (e : T.edgeSet) {j k : J} (h : e.val = s(j,k)) :
    ¬ (cutTree e).Reachable j k := by
  unfold cutTree
  have H := bridge e
  rw [h] at H ⊢
  exact (SimpleGraph.isBridge_iff.mp H).2

include hT cub in
theorem quotientAdj_tree (e : T.edgeSet) (j k : J) :
    quotientAdj L e (cellBits P bridge L hne j) (cellBits P bridge L hne k) ↔ e.val = s(j,k) := by
  constructor
  · rintro ⟨x,y,hx,hy,hx',hy',hd⟩
    have js : P.owns j x.orig := by
      obtain ⟨j',hj',hb⟩ := copy_bits_owned_cell P bridge L hne hT cub x
      have eq := cellBits_injective P bridge L hne hT cub (hb.symm.trans hx)
      exact eq ▸ hj'
    have ks : P.owns k y.orig := by
      obtain ⟨k',hk',hb⟩ := copy_bits_owned_cell P bridge L hne hT cub y
      have eq := cellBits_injective P bridge L hne hT cub (hb.symm.trans hy)
      exact eq ▸ hk'
    have je : j ∈ (e : Sym2 J) := P.interface_side _ _ _ (show P.owns j ((gluedSplitSpec P bridge).left e) from hx' ▸ js)
    have ke : k ∈ (e : Sym2 J) := P.interface_side _ _ _ (show P.owns k ((gluedSplitSpec P bridge).left e) from hy' ▸ ks)
    have ne : j ≠ k := fun he => hd (by rw [hx,hy,he])
    obtain ⟨a,b,hAB⟩ : ∃ a b, e.val = s(a,b) :=
      Sym2.ind (fun u v => ⟨u,v,rfl⟩) e.val
    rw [hAB,Sym2.mem_iff] at je ke
    rcases je with rfl|rfl <;> rcases ke with rfl|rfl
    · exact (ne rfl).elim
    · exact hAB
    · exact hAB.trans Sym2.eq_swap
    · exact (ne rfl).elim
  · intro h
    have hj : j ∈ (e : Sym2 J) := h.symm ▸ Sym2.mem_mk_left _ _
    have hk : k ∈ (e : Sym2 J) := h.symm ▸ Sym2.mem_mk_right _ _
    let u := cellBits P bridge L hne j e
    let v := cellBits P bridge L hne k e
    have hn : u ≠ v := fun eq => (edge_cut_of_ends bridge e h)
      ((cellBits_eq_iff P bridge L hne hT cub e j k).mp eq)
    exact ⟨bridgeCopy L e u,bridgeCopy L e v,
      interface_bits_of_cell P bridge L hne hT cub e j u hj rfl,
      interface_bits_of_cell P bridge L hne hT cub e k v hk rfl,rfl,rfl,
      fun h => hn (by simpa using h)⟩

include hT cub in
theorem bridge_fibre_iff_incident (e : T.edgeSet) (j : J) :
    (∃ t, (bridgeCopy L e t).bits = cellBits P bridge L hne j) ↔ j ∈ (e : Sym2 J) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,hk,hb⟩ := bridge_bits_has_cell P bridge L hne hT cub e t
    have e := cellBits_injective P bridge L hne hT cub (hb.symm.trans h)
    exact e ▸ hk
  · intro hj
    exact ⟨_,interface_bits_of_cell P bridge L hne hT cub e j _ hj rfl⟩

/-- Leaves of the gluing graph are vertices incident with exactly one
labelled edge. This does not assume equivalence to the physical quotient. -/
def GluingLeaf (T : SimpleGraph J) (j : J) : Prop :=
  ∃ e : T.edgeSet, j ∈ (e : Sym2 J) ∧ ∀ f : T.edgeSet, j ∈ (f : Sym2 J) → f = e

include hT cub in
theorem cell_incident_iff_out_edge (e : T.edgeSet) (j : J) :
    j ∈ (e : Sym2 J) ↔ ∃ z, quotientAdj L e (cellBits P bridge L hne j) z := by
  constructor
  · intro he
    obtain ⟨t,ht⟩ := (bridge_fibre_iff_incident P bridge L hne hT cub e j).mpr he
    refine ⟨(bridgeCopy L e (!t)).bits,?_⟩
    rw [← ht]
    exact ⟨_,_,rfl,rfl,rfl,rfl,by cases t <;> simp⟩
  · rintro ⟨z,x,y,hx,hy,hx',hy',hb⟩
    obtain ⟨j',hj,hs⟩ := copy_bits_owned_cell P bridge L hne hT cub x
    have e' := cellBits_injective P bridge L hne hT cub (hs.symm.trans hx)
    exact e' ▸ P.interface_side e false j' (show P.owns j' ((gluedSplitSpec P bridge).left e) from hx' ▸ hj)

include hT cub in
theorem glue_leaf_iff_quotient_leaf (j : J) :
    GluingLeaf T j ↔ ∃ p : T.edgeSet × Bool, LeafSide L p ∧
        (bridgeCopy L p.1 p.2).bits = cellBits P bridge L hne j := by
  constructor
  · rintro ⟨e,he,huniq⟩
    obtain ⟨t,ht⟩ := (bridge_fibre_iff_incident P bridge L hne hT cub e j).mpr he
    refine ⟨(e,t),?_,ht⟩
    intro f z hf
    exact huniq f ((cell_incident_iff_out_edge P bridge L hne hT cub f j).mpr
      ⟨z,ht ▸ hf⟩)
  · rintro ⟨⟨e,t⟩,hp,h⟩
    refine ⟨e,(bridge_fibre_iff_incident P bridge L hne hT cub e j).mp ⟨t,h⟩,?_⟩
    intro f hf
    obtain ⟨z,hz⟩ := (cell_incident_iff_out_edge P bridge L hne hT cub f j).mp hf
    exact hp f z (h.symm ▸ hz)

variable [Fintype V] [Fintype J] [Fintype T.edgeSet]

include hne hT cub in
/-- Equality of leaf counts is a theorem about the actual split quotient,
not a new hypothesis in the cost formula. -/
theorem glued_leaf_count :
    (leafSides L).card = (Finset.univ.filter (GluingLeaf T)).card := by
  let U := Finset.univ.filter (GluingLeaf T)
  let W := leafSides L
  let f := cellBits P bridge L hne
  let g := endpointBits L
  have inj : Set.InjOn g (↑W : Set (T.edgeSet × Bool)) :=
    fun p hp q _ h => leaf_bridge_bits_injective L (Finset.mem_filter.mp hp).2 h
  have hfg : U.image f = W.image g := by
    ext b
    constructor
    · rintro hb
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨p,hp,he⟩ := (glue_leaf_iff_quotient_leaf P bridge L hne hT cub j).mp
        (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,he⟩
    · rintro hb
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨j,hj,hs⟩ := bridge_bits_has_cell P bridge L hne hT cub p.1 p.2
      have H := (glue_leaf_iff_quotient_leaf P bridge L hne hT cub j).mpr
        ⟨p,(Finset.mem_filter.mp hp).2,hs⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩,hs.symm⟩
  change W.card = U.card
  rw [← Finset.card_image_of_injOn inj,← hfg,
    Finset.card_image_of_injective U (cellBits_injective P bridge L hne hT cub)]

include hT cub in
theorem glued_bits_image :
    Finset.univ.image (cellBits P bridge L hne) = quotientVertices L := by
  ext b
  constructor
  · intro hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c,hc⟩ := cellBits_seen P bridge L hne hT cub j
    exact (quotientVertices_mem L _).mpr ⟨c,hc⟩
  · intro hb
    obtain ⟨c,rfl⟩ := (quotientVertices_mem L _).mp hb
    obtain ⟨j,_,hj⟩ := copy_bits_owned_cell P bridge L hne hT cub c
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm⟩

end
end CP07V97.AM11

#print axioms CP07V97.AM11.quotientAdj_tree
#print axioms CP07V97.AM11.glued_leaf_count
#print axioms CP07V97.AM11.glued_bits_image
