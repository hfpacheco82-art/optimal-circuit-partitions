import TIR3MixedTreeProjection
import TIR3PairPortLocal
import TIR3PhysicalPalettePairs
import M07V80OrderPath

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph TIR3.TricolourGraph TIR3.PhysicalPalettePaths
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
namespace TIR3.PhysicalPairSeparation
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))

include hc in
theorem label_at_other (v : {x : V // x ∈ S}) (i : Fin 3) {c : C}
    (h : c ∈ active (colour S d cv v) i) :
    c ∈ totalPal S d cv (other L v.val i) := by
  let w := other L v.val i
  have hw : w ∈ G.ends (L.port v.val i) := (other_spec L v.val i).1
  by_cases ws : w ∈ S
  · obtain ⟨j,hj⟩ := port_onto L w _ ((mem_ports G _ _).mpr hw)
    have hEq := TIR3.PhysicalColours.internal_transfer L S d hc cv v ⟨w,ws⟩ i j hj.symm
    rw [hEq] at h
    change c ∈ totalPal S d cv w
    simpa [totalPal,ws] using active_subset _ _ h
  · have hEq := TIR3.PhysicalColours.exterior_singleton L S d hc cv v i ⟨w,ws⟩ hw
    rw [hEq] at h
    change c ∈ totalPal S d cv w
    simpa [totalPal,ws] using h

theorem reach_to_outside (K : Finset V) {a b : V} (ha : a ∉ K) (hb : b ∉ K)
    (h : Relation.ReflTransGen (Link (Adjacent G) (fun v => v ∉ K)) a b) :
    (outsideSimpleGraph G K).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  revert hb
  induction h with
  | refl => intro hb; exact Reachable.rfl
  | @tail x y _ hh ih =>
    intro hy
    have e : (outsideSimpleGraph G K).Adj ⟨x,hh.1⟩ ⟨y,hy⟩ := hh.2.2
    exact (ih hh.1).trans e.reachable

include hc in
/-- Two different colours incident to the removed component cannot be
joined by a physical path avoiding the two vertices of that component. -/
theorem no_join_after_pair
    {u v : {x : V // x ∈ S}} (bad : SelectedComponent L q S d cv)
    (pair : ∀ x : {x : V // x ∈ S}, componentOf L q S d cv x = bad → x = u ∨ x = v)
    (tree : (incidence (row (componentOf L q S d cv)
      (fun x => totalPal S d cv x.val))).IsTree)
    {a b : V} (ha : a ∉ ({u.val,v.val} : Finset V))
    (hb : b ∉ ({u.val,v.val} : Finset V)) {c₁ c₂ : C}
    (hc₁ : c₁ ∈ row (componentOf L q S d cv) (fun x => totalPal S d cv x.val) bad)
    (hc₂ : c₂ ∈ row (componentOf L q S d cv) (fun x => totalPal S d cv x.val) bad)
    (hne : c₁ ≠ c₂) (hpa : c₁ ∈ totalPal S d cv a) (hpb : c₂ ∈ totalPal S d cv b) :
    ¬ Relation.ReflTransGen (Link (Adjacent G) (fun x => x ∉ ({u.val,v.val} : Finset V))) a b := by
  classical
  intro hp
  let K : Finset V := {u.val,v.val}
  let W := {x : V // x ∉ K}
  let F := outsideSimpleGraph G K
  let P := fun x : W => x.val ∈ S
  let comp (x : {x // P x}) := componentOf L q S d cv ⟨x.val.val,x.property⟩
  let ex (x : {x // ¬ P x}) := TIR3.PhysicalColours.owner S d cv
    (.inr (Quot.mk _ ⟨x.val.val,x.property⟩))
  let p (x : W) := totalPal S d cv x.val
  let R := row (componentOf L q S d cv) (fun x => totalPal S d cv x.val)
  have avoids (x : {x // P x}) : comp x ≠ bad := by
    intro he
    rcases pair ⟨x.val.val,x.property⟩ he with h | h
    · exact x.val.property (mem_insert.mpr (Or.inl (congrArg Subtype.val h)))
    · exact x.val.property (mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg Subtype.val h))))
  have inc (x : {x // P x}) : p x.val ⊆ R (comp x) := by
    intro c h
    exact mem_biUnion.mpr ⟨⟨x.val.val,x.property⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,h⟩
  have ext (x : {x // ¬ P x}) : p x.val = {ex x} := by
    have h : x.val.val ∉ S := x.property
    simp [p,ex,totalPal,h]
  have overlap {x y : W} (h : F.Adj x y) : ∃ c ∈ p x, c ∈ p y := by
    obtain ⟨hne,e,he⟩ := h
    exact physical_palettes_meet L S d cv hc (u := x.val) (v := y.val) ⟨hne,e,trivial,he⟩
  have hbad := TIR3.MixedTreeProjection.ends_cannot_join F P comp ex R p bad
    avoids inc ext overlap tree.IsAcyclic (u := ⟨a,ha⟩) (v := ⟨b,hb⟩)
    hc₁ hc₂ hne hpa hpb
  exact hbad (reach_to_outside (G := G) K ha hb hp)

private theorem remaining_ports : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide

include hc in
/-- Each paired edge is an actual separating edge and is not the opening.
The data are those of the original compressed cover, including the
component-colour tree previously obtained in Lean. -/
theorem pair_is_separator [DecidableRel (J L q S d cv).Adj]
    (ho : ∀ (v : {x : V // x ∈ S}) (i : Fin 3),
      L.port v.val i = q → (active (colour S d cv v) i).card ≤ 1)
    {u v : {x : V // x ∈ S}} (he : (J L q S d cv).Adj u.val v.val)
    (degree : (J L q S d cv).degree u.val = 1)
    (pair : ∀ x : {x : V // x ∈ S}, componentOf L q S d cv x = componentOf L q S d cv u →
      x = u ∨ x = v)
    (tree : (incidence (row (componentOf L q S d cv)
      (fun x => totalPal S d cv x.val))).IsTree) :
    ∃ e, e ≠ q ∧ G.ends e = {u.val,v.val} ∧ SplitEdge (Adjacent G) u.val v.val := by
  obtain ⟨i,hi,hov⟩ := (physical_neighbor_iff L (keep L q S d cv) u.val v.val).mp he
  have hEnd : G.ends (L.port u.val i) = {u.val,v.val} := by
    rw [port_ends_exact,hov]
  refine ⟨L.port u.val i,hi.1,hEnd,⟨he.1,_,hEnd⟩,?_⟩
  intro conn
  obtain ⟨j,k,hj,hk,hjk⟩ := remaining_ports i
  have hu := TIR3.PairPortLocal.degree_one_repeated_colour L q S d cv hc ho u i degree hi
  let c₁ := colour S d cv u k.castSucc
  let c₂ := colour S d cv u j.castSucc
  have H₁ : c₁ ∈ active (colour S d cv u) j := by simp [c₁,(hu.2 j k hj hk hjk).1]
  have H₂ : c₂ ∈ active (colour S d cv u) k := by simp [c₂,(hu.2 k j hk hj hjk.symm).1]
  have hne : c₁ ≠ c₂ := (hu.2 j k hj hk hjk).2.2.symm
  have outside (a : Fin 3) (ha : a ≠ i) : other L u.val a ∉ ({u.val,v.val} : Finset V) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨(other_spec L u.val a).2,
      fun heq => ha (other_injective L u.val (heq.trans hov.symm))⟩
  have row_mem (w : Fin 3) {c : C} (h : c ∈ active (colour S d cv u) w) :
      c ∈ row (componentOf L q S d cv) (fun x => totalPal S d cv x.val) (componentOf L q S d cv u) := by
    refine mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩
    simpa [totalPal,u.property] using active_subset _ _ h
  have no := no_join_after_pair L q S d cv hc (componentOf L q S d cv u) pair
    tree (outside j hj) (outside k hk) (row_mem j H₁) (row_mem k H₂) hne
    (label_at_other L S d cv hc u j H₁) (label_at_other L S d cv hc u k H₂)
  apply no
  simp only [mem_insert,mem_singleton,not_or] at outside
  exact link_mono (Adjacent G) (fun x hx => by simpa [DeleteTwo] using hx)
    (conn _ _ (outside j hj) (outside k hk))

end TIR3.PhysicalPairSeparation

#print axioms TIR3.PhysicalPairSeparation.label_at_other
#print axioms TIR3.PhysicalPairSeparation.no_join_after_pair

#print axioms TIR3.PhysicalPairSeparation.pair_is_separator
