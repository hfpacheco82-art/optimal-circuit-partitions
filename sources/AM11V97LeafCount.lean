import AM11V97Cost

open scoped BigOperators
open TIR2.V88.Separators

namespace CP07V97.AM11
noncomputable section
open Classical
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [Fintype I] {adj : V → V → Prop}
variable {M : SplitSpec (I := I) adj} (L : SideLabels M)

abbrev endpointBits (p : I × Bool) : I → Bool := (bridgeCopy L p.1 p.2).bits

def endpointFibre (b : I → Bool) : Finset (I × Bool) :=
  Finset.univ.filter (fun p => endpointBits L p = b)

def quotientVertices : Finset (I → Bool) := Finset.univ.image (fun c : Copy L => c.bits)
@[simp] theorem quotientVertices_mem (b : I → Bool) :
    b ∈ quotientVertices L ↔ ∃ c : Copy L, c.bits = b := by simp [quotientVertices]

@[simp] theorem endpointFibre_mem (b : I → Bool) (p : I × Bool) :
    p ∈ endpointFibre L b ↔ endpointBits L p = b := by simp [endpointFibre]

theorem leafSide_iff_degree_one (p : I × Bool) :
    LeafSide L p ↔ (endpointFibre L (endpointBits L p)).card = 1 := by
  constructor
  · intro hp
    apply Finset.card_eq_one.mpr
    refine ⟨p,?_⟩
    ext q
    simp only [endpointFibre_mem,Finset.mem_singleton]
    exact ⟨fun h => (leaf_bridge_bits_injective L hp h.symm).symm,fun h => h ▸ rfl⟩
  · intro h j c hj
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h
    have H (r : I × Bool) (hr : endpointBits L r = endpointBits L p) : r = p := by
      have ep : p ∈ endpointFibre L (endpointBits L p) := (endpointFibre_mem _ _ _).mpr rfl
      have er : r ∈ endpointFibre L (endpointBits L p) := (endpointFibre_mem _ _ _).mpr hr
      rw [hq] at ep er
      exact (Finset.mem_singleton.mp er).trans (Finset.mem_singleton.mp ep).symm
    rcases (quotient_one_edge_per_index L j).2 _ _ hj with h|h
    · exact congrArg Prod.fst (H (j,false) h.1.symm)
    · exact congrArg Prod.fst (H (j,true) h.1.symm)

theorem endpointFibre_pos [Nonempty I] {A : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L A) x y)
    (b : I → Bool) (hb : b ∈ quotientVertices L) : 0 < (endpointFibre L b).card := by
  by_contra! h
  have E : ∀ j c, ¬ quotientAdj L j b c := by
    intro j c hj
    rcases (quotient_one_edge_per_index L j).2 _ _ hj with hj|hj
    · have h' := Finset.card_pos.mpr ⟨(j,false),(endpointFibre_mem L _ _).mpr hj.1.symm⟩
      omega
    · have h' := Finset.card_pos.mpr ⟨(j,true),(endpointFibre_mem L _ _).mpr hj.1.symm⟩
      omega
  have ends (c : I → Bool)
      (hpath : Relation.ReflTransGen (fun p q => ∃ j, quotientAdj L j p q) b c) : c = b := by
    induction hpath with
    | refl => rfl
    | @tail x y _ link hx =>
      obtain ⟨j,hj⟩ := link
      exact (E j y (hx ▸ hj)).elim
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨i⟩ := ‹Nonempty I›
  have h0 := ends (endpointBits L (i,false))
    (quotient_connected L (hconn x (bridgeCopy L i false)))
  have h1 := ends (endpointBits L (i,true))
    (quotient_connected L (hconn x (bridgeCopy L i true)))
  have hno := congrFun (h0.trans h1.symm) i
  simp at hno

theorem leafSides_card_eq_degree_one :
    (leafSides L).card = ((quotientVertices L).filter (fun b => (endpointFibre L b).card = 1)).card := by
  have inj : Set.InjOn (endpointBits L) (↑(leafSides L) : Set (I × Bool)) :=
    fun p hp q _ h => leaf_bridge_bits_injective L (Finset.mem_filter.mp hp).2 h
  have hi : (leafSides L).image (endpointBits L) =
      (quotientVertices L).filter (fun b => (endpointFibre L b).card = 1) := by
    ext b
    constructor
    · intro hb
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨bridgeCopy L p.1 p.2,Finset.mem_univ _,rfl⟩,
          (leafSide_iff_degree_one L p).mp (Finset.mem_filter.mp hp).2⟩
    · intro hb
      have hd := (Finset.mem_filter.mp hb).2
      obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hd
      have H : endpointBits L p = b := (endpointFibre_mem _ _ _).mp (by simp [hp])
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (leafSide_iff_degree_one L p).mpr (H.symm ▸ hd)⟩,H⟩
  rw [← hi,Finset.card_image_of_injOn inj]

/-- At least two actual leaves when the v88 split has a nonempty collection
of separators. The proof uses the previously certified vertex count of the
connected split quotient; it does not assume the graph-theoretic tree fact. -/
theorem leafSides_card_ge_two [Nonempty I] [Nonempty V] {A : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L A) x y) :
    2 ≤ (leafSides L).card := by
  let T := quotientVertices L
  let U := T.filter (fun b => (endpointFibre L b).card = 1)
  have hc : T.card = Fintype.card I + 1 := component_count L hconn
  have ht : 2 * Fintype.card I = ∑ b ∈ T, (endpointFibre L b).card := by
    have hh := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (I × Bool))) (t := T) (f := endpointBits L)
      (fun p _ => Finset.mem_image.mpr ⟨bridgeCopy L p.1 p.2, Finset.mem_univ _, rfl⟩)
    simpa [endpointFibre,Nat.mul_comm] using hh
  have hs : U ⊆ T := Finset.filter_subset _ _
  have hU : ∑ b ∈ U, (endpointFibre L b).card = U.card := by
    rw [← Nat.mul_one U.card]
    apply Finset.sum_const_nat
    intro b hb
    exact (Finset.mem_filter.mp hb).2
  have hN : 2 * (T \ U).card ≤ ∑ b ∈ T \ U, (endpointFibre L b).card := by
    rw [show 2 * (T \ U).card = ∑ _b ∈ T \ U, (2 : Nat) by simp [Nat.mul_comm]]
    apply Finset.sum_le_sum
    intro b hb
    have hTb := (Finset.mem_sdiff.mp hb).1
    have hUb := (Finset.mem_sdiff.mp hb).2
    have hp := endpointFibre_pos L hconn b hTb
    have hn : (endpointFibre L b).card ≠ 1 :=
      fun h => hUb (Finset.mem_filter.mpr ⟨hTb,h⟩)
    omega
  have he := Finset.sum_sdiff (f := fun b => (endpointFibre L b).card) hs
  rw [hU,← ht] at he
  change (∑ b ∈ T \ U, (endpointFibre L b).card) + U.card = 2 * Fintype.card I at he
  rw [Finset.card_sdiff hs,hc] at hN
  have hsup := Finset.card_le_card hs
  rw [hc] at hsup
  rw [leafSides_card_eq_degree_one L]
  change 2 ≤ U.card
  omega

theorem actual_path_cost_lower [Nonempty I] [Nonempty V]
    (sym : Symmetric adj) (irr : Irreflexive adj) (cub : Cubic adj) (bc : Biconn adj)
    {s t : V} (openEdge : adj s t) (notSelected : ∀ i, ¬ Ends (M := M) s t i) :
    2 * Fintype.card I + 8 ≤ Fintype.card V := by
  let L := labels M sym cub bc
  have h := actual_v88_vertex_lower L sym irr cub bc openEdge notSelected
  have l := leafSides_card_ge_two L
    (enlarge_connected_of_open L sym irr cub bc openEdge notSelected)
  omega

end
end CP07V97.AM11

#print axioms CP07V97.AM11.leafSides_card_eq_degree_one
#print axioms CP07V97.AM11.leafSides_card_ge_two
#print axioms CP07V97.AM11.actual_path_cost_lower
