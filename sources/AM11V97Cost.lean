import AM11V97Leaf
import M08V88GraphCount

open scoped BigOperators
open TIR2.V88.Separators

namespace CP07V97.AM11
noncomputable section
open Classical
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] {adj : V → V → Prop}
variable {M : SplitSpec (I := I) adj} (L : SideLabels M)

/-- The side of a labelled separator is a leaf when its base component has
no other incident bridge in the actual v88 quotient. -/
def LeafSide (p : I × Bool) : Prop :=
  ∀ j c, quotientAdj L j (bridgeCopy L p.1 p.2).bits c → j = p.1

theorem leafSide_incidence (i : I) (t : Bool) :
    quotientAdj L i (bridgeCopy L i t).bits (bridgeCopy L i (!t)).bits := by
  refine ⟨_,_,rfl,rfl,rfl,rfl,?_⟩
  cases t <;> simp

/-- After removing the sole bridge of a leaf, every reachable copy
keeps precisely the leaf's full bit vector. -/
theorem leaf_reach_preserves {A : V → V → Prop} (p : I × Bool)
    (hp : LeafSide L p) (x : Copy L)
    (h : Relation.ReflTransGen (mixed L A (fun j => j ≠ p.1)) (bridgeCopy L p.1 p.2) x) :
    x.bits = (bridgeCopy L p.1 p.2).bits := by
  induction h with
  | refl => rfl
  | @tail x y h e ih =>
    rcases e with e|⟨j,hj,e⟩
    · exact e.1.2.symm.trans ih
    · exact (hj (hp j y.bits ⟨x,y,ih,rfl,e⟩)).elim

theorem leaf_component_bits {A : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L A) x y)
    (p : I × Bool) (hp : LeafSide L p) (x : Copy L) (hx : x.bits p.1 = p.2) :
    x.bits = (bridgeCopy L p.1 p.2).bits := by
  have K : Relation.ReflTransGen (mixed L A (fun _ => True)) (bridgeCopy L p.1 p.2) x := by
    clear hx
    have H := hconn (bridgeCopy L p.1 p.2) x
    induction H with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih =>
      apply ih.tail
      rcases e with e|⟨j,e⟩
      · exact .inl e
      · exact .inr ⟨j,trivial,e⟩
  have N := erase_aux_same_bit L p.1 (show (bridgeCopy L p.1 p.2).bits p.1 = x.bits p.1 by
    simpa using hx.symm) K
  exact leaf_reach_preserves L p hp x (mixed_mono L (fun _ hh => hh.2) N)

theorem leaf_side_no_other_endpoint {A : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L A) x y)
    (p : I × Bool) (hp : LeafSide L p) {x : V} (hx : x ∈ sideInterior L p.1 p.2)
    (j : I) : ¬ Endpoint M j x := by
  intro hj
  have hx' := (mem_sideInterior L p.1 p.2 x).mp hx
  have ne : j ≠ p.1 := fun e => hx'.1 (e ▸ hj)
  let c := defaultCopy L x
  let d := copyAt L x (fun k => if k = j then !(L.side k x) else L.side k x)
    (by intro k hk; have hn : k ≠ j := fun e => hk (e.symm ▸ hj); simp [hn])
  have hc : c.bits p.1 = p.2 := hx'.2
  have hd : d.bits p.1 = p.2 := by change (if p.1 = j then _ else _) = _; simp [ne.symm,hx'.2]
  have H := congrFun ((leaf_component_bits L hconn p hp c hc).trans
    (leaf_component_bits L hconn p hp d hd).symm) j
  simp [c,d,defaultCopy,copyAt] at H

theorem leaf_bridge_bits_injective {p q : I × Bool} (hp : LeafSide L p)
    (h : (bridgeCopy L p.1 p.2).bits = (bridgeCopy L q.1 q.2).bits) : p = q := by
  have hidx : q.1 = p.1 := hp q.1 _ (h ▸ leafSide_incidence L q.1 q.2)
  have ht := congrFun h p.1
  apply Prod.ext hidx.symm
  simpa [hidx] using ht

theorem leaf_sides_disjoint {A : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L A) x y)
    {p q : I × Bool} (hp : LeafSide L p) (hq : LeafSide L q) (ne : p ≠ q) :
    Disjoint (sideInterior L p.1 p.2) (sideInterior L q.1 q.2) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  let c := defaultCopy L x
  have hc : c.bits p.1 = p.2 := ((mem_sideInterior L p.1 p.2 x).mp hx).2
  have hd : c.bits q.1 = q.2 := ((mem_sideInterior L q.1 q.2 x).mp hy).2
  exact ne (leaf_bridge_bits_injective L hp ((leaf_component_bits L hconn p hp c hc).symm.trans
    (leaf_component_bits L hconn q hq c hd)))

variable [Fintype I]
def leafSides : Finset (I × Bool) := Finset.univ.filter (LeafSide L)

/-- A finite family of all actual quotient leaves and the original vertices
at selected endpoints are disjoint. This realizes the lower bound without
assuming a disjoint packing of interior vertices as a separate input. -/
theorem actual_v88_vertex_lower
    (sym : Symmetric adj) (irr : Irreflexive adj) (cub : Cubic adj) (bc : Biconn adj)
    {s t : V} (openEdge : adj s t) (notSelected : ∀ i, ¬ Ends (M := M) s t i) :
    2 * Fintype.card I + 4 * (leafSides L).card ≤ Fintype.card V := by
  let sides := leafSides L
  let B (p : I × Bool) := sideInterior L p.1 p.2
  let f (p : I × Bool) := if p.2 then M.left p.1 else M.right p.1
  let E := Finset.univ.image f
  have hconn := enlarge_connected_of_open L sym irr cub bc openEdge notSelected
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have endpoint (p : I × Bool) : Endpoint M p.1 (f p) := by
      obtain ⟨k,b⟩ := p
      cases b
      · exact .inr rfl
      · exact .inl rfl
    have eq : i = j := M.disjoint i j _ (endpoint (i,x))
      (show Endpoint M j (f (i,x)) from e.symm ▸ endpoint (j,y))
    subst j
    cases x <;> cases y
    · rfl
    · exact ((M.distinct i) e.symm).elim
    · exact ((M.distinct i) e).elim
    · rfl
  have EC : E.card = 2 * Fintype.card I := by
    rw [Finset.card_image_of_injective _ inj]
    simp [Nat.mul_comm]
  have H : (↑sides : Set (I × Bool)).PairwiseDisjoint B := by
    intro p hp q hq ne
    exact leaf_sides_disjoint L hconn (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 ne
  have Hd : Disjoint E (sides.biUnion B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx'⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    apply leaf_side_no_other_endpoint L hconn p (Finset.mem_filter.mp hp).2 hx' q.1
    obtain ⟨j,b⟩ := q
    cases b
    · exact .inr rfl
    · exact .inl rfl
  have Hsize : 4 * sides.card ≤ (sides.biUnion B).card := by
    rw [Finset.card_biUnion H]
    calc
      _ = ∑ _p ∈ sides, (4 : Nat) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun p _ => sideInterior_card_ge_four L sym irr cub _ _)
  have total := Finset.card_le_univ (E ∪ sides.biUnion B)
  rw [Finset.card_union_of_disjoint Hd, EC] at total
  change 2 * Fintype.card I + 4 * sides.card ≤ Fintype.card V
  omega

end
end CP07V97.AM11

#print axioms CP07V97.AM11.leaf_component_bits
#print axioms CP07V97.AM11.actual_v88_vertex_lower
