import AM11V98PhysicalFinal
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped BigOperators symmDiff
open TIR2.V88.Separators TIR2.Amigo05.V70 TIR2.V57.Geometry

namespace TIR2.AM13.Tree
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} (L : SideLabels M)
variable (sym : Symmetric adj) (irr : Irreflexive adj) (cub : Cubic adj) (bc : Biconn adj)
variable {s t : V} (hs : adj s t) (ho : ∀ i, ¬ Ends (M := M) s t i)

abbrev Cells := { b : I → Bool // b ∈ Finset.univ.image (fun x : Copy L => x.bits) }

theorem bits_mem_cells (x : Copy L) : x.bits ∈ Finset.univ.image (fun x : Copy L => x.bits) :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem one_index {i j : I} {x y : I → Bool}
    (hi : quotientAdj L i x y) (hj : quotientAdj L j x y) : i = j := by
  by_contra h
  obtain ⟨p,q,rfl,rfl,hp⟩ := hi
  obtain ⟨a,b,ha,hb,hq⟩ := hj
  exact hp.2.2 (ha ▸ hb ▸ aux_other_bits L h hq)

def cellGraph : SimpleGraph (Cells L) where
  Adj x y := ∃ i, quotientAdj L i x.val y.val
  symm := by
    rintro x y ⟨i,u,v,hu,hv,huv⟩
    exact ⟨i,v,u,hv,hu,huv.2.1,huv.1,huv.2.2.symm⟩
  loopless := by
    rintro x ⟨i,u,v,hu,hv,h⟩
    exact h.2.2 (congrFun (hu.trans hv.symm) i)

def bridgeVertex (i : I) (b : Bool) : Cells L :=
  ⟨(bridgeCopy L i b).bits,bits_mem_cells L _⟩

def bridgeEdge (i : I) : (cellGraph L).edgeSet :=
  ⟨s(bridgeVertex L i false, bridgeVertex L i true),
    (SimpleGraph.mem_edgeSet _).mpr ⟨i,(quotient_one_edge_per_index L i).1⟩⟩

theorem bridgeEdge_inj : Function.Injective (bridgeEdge L) := by
  intro i j h
  have hh := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp hh with h|h
  · have H := (quotient_one_edge_per_index L i).1
    have H' := (quotient_one_edge_per_index L j).1
    change quotientAdj L i (bridgeVertex L i false).val (bridgeVertex L i true).val at H
    change quotientAdj L j (bridgeVertex L j false).val (bridgeVertex L j true).val at H'
    exact one_index L H (h.1.symm ▸ h.2.symm ▸ H')
  · have H := (quotient_one_edge_per_index L i).1
    have H' : (cellGraph L).Adj (bridgeVertex L j true) (bridgeVertex L j false) :=
      (cellGraph L).symm ⟨j,(quotient_one_edge_per_index L j).1⟩
    obtain ⟨j',hj'⟩ := H'
    have hji : j' = j := by
      obtain ⟨a,b,ha,hb,hab⟩ := hj'
      exact one_index L
        (show quotientAdj L j' (bridgeVertex L j false).val (bridgeVertex L j true).val from
          ⟨b,a,hb,ha,hab.2.1,hab.1,hab.2.2.symm⟩)
        (quotient_one_edge_per_index L j).1
    subst j'
    change quotientAdj L i (bridgeVertex L i false).val (bridgeVertex L i true).val at H
    exact one_index L H (h.1.symm ▸ h.2.symm ▸ hj')

theorem bridgeEdge_surj : Function.Surjective (bridgeEdge L) := by
  rintro ⟨e,he⟩
  obtain ⟨x,y,rfl⟩ : ∃ x y : Cells L, e = s(x,y) :=
    Sym2.ind (fun u v => ⟨u,v,rfl⟩) e
  obtain ⟨i,hi⟩ := (SimpleGraph.mem_edgeSet _).mp he
  refine ⟨i,Subtype.ext ?_⟩
  rcases (quotient_one_edge_per_index L i).2 _ _ hi with h|h
  · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h.1.symm,Subtype.ext h.2.symm⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h.2.symm,Subtype.ext h.1.symm⟩)

def bridgeEquiv : I ≃ (cellGraph L).edgeSet :=
  Equiv.ofBijective _ ⟨bridgeEdge_inj L,bridgeEdge_surj L⟩

include sym irr cub bc hs ho in
/-- Distinct bit vectors are never identified, and deleting the opened
edge does not split a cell: component equality is equality of bit vectors. -/
theorem opened_cell_iff (x y : Copy L) :
    Relation.ReflTransGen (boundedCore L (Enabled s t)) x y ↔ x.bits = y.bits :=
  core_reach_iff_bits L sym (fun i => ⟨aux_kept ho i,
    fun h => aux_kept ho i (h.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩))⟩)
    (base_open_connected sym irr cub bc hs) x y

theorem cell_connected_of_enlarged {P : V → V → Prop}
    (hc : ∀ x y, Relation.ReflTransGen (enlarged L P) x y) :
    (cellGraph L).Preconnected := by
  intro x y
  obtain ⟨a,hma,ha⟩ := Finset.mem_image.mp x.property
  obtain ⟨b,hmb,hb⟩ := Finset.mem_image.mp y.property
  have h : (⟨a.bits,bits_mem_cells L a⟩ : Cells L) = x := Subtype.ext ha
  have h' : (⟨b.bits,bits_mem_cells L b⟩ : Cells L) = y := Subtype.ext hb
  rw [← h, ← h']
  clear x y ha hb h h' hma hmb
  have q := hc a b
  induction q with
  | refl => exact .refl _
  | @tail a b q he ih =>
    rcases he with he|⟨i,hi⟩
    · exact (Subtype.ext he.1.2 : (⟨a.bits,bits_mem_cells L a⟩ : Cells L) = ⟨b.bits,bits_mem_cells L b⟩) ▸ ih
    · exact ih.trans ⟨SimpleGraph.Walk.cons ⟨i,_,_,rfl,rfl,hi⟩ SimpleGraph.Walk.nil⟩

include sym irr cub bc hs ho in
theorem opened_cell_tree : (cellGraph L).IsTree ∧ Fintype.card (Cells L) = Fintype.card I + 1 := by
  classical
  letI : Nonempty V := ⟨s⟩
  have hc := enlarge_connected_of_open L sym irr cub bc hs ho
  have hcard : Fintype.card (Cells L) = Fintype.card I + 1 := by
    rw [Fintype.card_coe]
    exact component_count L hc
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_,?_⟩,hcard⟩
  · haveI : Nonempty (Cells L) := ⟨⟨(defaultCopy L s).bits,bits_mem_cells L _⟩⟩
    exact ⟨cell_connected_of_enlarged L hc⟩
  · rw [← Nat.card_congr (bridgeEquiv L),Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,hcard]

#print axioms opened_cell_iff
#print axioms opened_cell_tree
end
end TIR2.AM13.Tree
