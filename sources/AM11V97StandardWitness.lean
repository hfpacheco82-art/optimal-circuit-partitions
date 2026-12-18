import AM11V97StandardTree
import AM11V97QuotientEdges
import AM11V97Witness
import AM11V97Effect

namespace TIR2.AM11.V97
open TIR2.V88.Separators TIR2.V57.Geometry TIR2.Amigo05.V70
open TIR2.CP07.V96
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

local instance standardRetainedFintype {V I : Type*} [Finite V] {adj : V → V → Prop}
    (M : SplitSpec (I := I) adj) : Fintype (Retained M) := Fintype.ofFinite _

variable {J : Type*} [Fintype J] [DecidableEq J] (T : SimpleGraph J)
variable [Fintype T.edgeSet]

/-- Every nontrivial ordinary finite tree has the physical v88 expansion.
The exact labelled quotient, actual minimal columns, every literal row,
and spectrum of arbitrary occurrence masks are part of the conclusion. -/
theorem standard_tree_witness (ht : T.IsTree) (hm : 0 < Fintype.card T.edgeSet) :
    ∃ (pos : ∀ j, 0 < Fintype.card (Inc T j))
      (bridge : ∀ e : T.edgeSet, T.IsBridge e.val) (l : Leaf T),
      let a := assembly T pos
      let M := assemblySpec T pos bridge
      let L := witnessLabels T pos ht.isConnected bridge
      let N := witnessNbr T pos
      let s : PV T := .inr (l,1)
      let t : PV T := .inr (l,2)
      let A := Enabled s t
      let sym := glued_symm a
      let irr := glued_irrefl a
      let hC := assembly_cubic T pos
      let hB := glued_biconn a ht.isConnected
      let hs := assembly_opening T pos l
      let hopen := opening_unmarked T pos l bridge
      Fintype.card (PV T) = 2 * Fintype.card T.edgeSet + 4 * Fintype.card (Leaf T) ∧
      (∀ e : T.edgeSet, SplitEdge (glued a) (M.left e) (M.right e)) ∧
      (∀ c : AllIndex L, MinimalOpen N A (allColumn N sym c)) ∧
      (∀ v j, ∃! c : AllIndex L, hasPoint (allColumn N sym c v) j = true) ∧
      Fintype.card (AllIndex L) = Fintype.card (PV T) + 1 ∧
      (∃ z, TIR2.M08.V88.LiteralFeasible (pointSig N (A := A)) z ∧
        (∑ c, z c) = (Fintype.card (PV T) : ℝ) + 1) ∧
      (∃ f : J → (T.edgeSet → Bool), Function.Injective f ∧
        Finset.univ.image f = CP07V97.AM11.quotientVertices L ∧
        ∀ e j k, quotientAdj L e (f j) (f k) ↔ e.val = s(j,k)) ∧
      (∃ (j k : Fin 3) (q : Right L),
        N.nbr s j = t ∧ N.nbr t k = s ∧
        (∀ c : AllIndex L, flagAt (allColumn N sym c s) j = true ↔ c = rightIndex L q) ∧
        (∀ c : AllIndex L, flagAt (allColumn N sym c t) k = true ↔ c = rightIndex L q) ∧
        (∀ d : ℤ, (∃ H, literalClosedEffect L N sym q H = d) ↔
          -(2 * (Fintype.card T.edgeSet : ℤ)) ≤ d ∧ d ≤ 2 * (Fintype.card T.edgeSet : ℤ)) ∧
        let e := openedLabels L sym irr hC hB hs hopen q
        Module.finrank Bit
          (LinearMap.range (incidence (e ∘ lft L) (e ∘ rgt L N sym irr))) =
            4 * Fintype.card T.edgeSet + 1) := by
  classical
  haveI : Nonempty T.edgeSet := Fintype.card_pos_iff.mp hm
  obtain ⟨hconn,hbr,hpos,⟨l⟩⟩ := standard_tree_normalization T ht hm
  refine ⟨hpos,hbr,l,?_⟩
  let a := assembly T hpos
  let L := witnessLabels T hpos ht.isConnected hbr
  let N := witnessNbr T hpos
  let ts := assembly_opening T hpos l
  let hNo := opening_unmarked T hpos l hbr
  have cub := assembly_cubic T hpos
  have bc := glued_biconn a ht.isConnected
  have hn (j : J) : ∃ v, a.owns j v := by
    have H := Fintype.card_pos_iff.mp (hpos j)
    obtain ⟨e⟩ := H
    exact ⟨a.interface e.val false,a.interface_owns e.val false j e.property⟩
  obtain ⟨hc,ho,hcard⟩ := witness_minimal_partition T hpos ht.isConnected hbr l
  refine ⟨assembly_card T,(assemblySpec T hpos hbr).edge,hc,ho,hcard,
    witness_literal T hpos ht.isConnected hbr l,?_,?_⟩
  · exact ⟨CP07V97.AM11.cellBits a hbr L hn,
      CP07V97.AM11.cellBits_injective a hbr L hn ht.isConnected cub,
      CP07V97.AM11.glued_bits_image a hbr L hn ht.isConnected cub,
      CP07V97.AM11.quotientAdj_tree a hbr L hn ht.isConnected cub⟩
  · obtain ⟨j,k,q,hj,hk,hL,hR,heff⟩ :=
      literal_effects_spectrum L N (glued_symm a) (glued_irrefl a) cub bc ts hNo
    refine ⟨j,k,q,hj,hk,hL,hR,heff,?_⟩
    obtain ⟨j',k',q',hj',hk',hL',hR',_,hrank⟩ :=
      witness_physical_spectrum T hpos ht.isConnected hbr l
    have jEq : j' = j := N.inject _ (hj'.trans hj.symm)
    subst j'
    have hpa := (hL' (rightIndex L q')).mpr rfl
    have qEq : q' = q := rightIndex_injective L ((hL (rightIndex L q')).mp hpa)
    subst q'
    exact hrank

#print axioms standard_tree_witness
end
end TIR2.AM11.V97
