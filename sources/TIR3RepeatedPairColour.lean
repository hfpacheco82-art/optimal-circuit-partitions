import TIR3PhysicalPairSeparation

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph TIR3.TricolourGraph TIR3.PhysicalPalettePaths
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.PhysicalPairSeparation TIR3.PairPortLocal

namespace TIR3.RepeatedPairColour
set_option linter.unusedSectionVars false

theorem reach_contact {V : Type*} (A : V → V → Prop) (bc : Biconn A)
    {u v x : V} (huv : u ≠ v) (hx : DeleteTwo u v x) :
    ∃ z, DeleteTwo u v z ∧ Relation.ReflTransGen (Link A (DeleteTwo u v)) x z ∧ A z v := by
  by_contra hn
  let P (z : V) := DeleteTwo u v z ∧ Relation.ReflTransGen (Link A (DeleteTwo u v)) x z
  have H := reach_closed A (bc u x v hx.1 huv.symm) (Q := P)
    ⟨hx,.refl⟩ (by
      intro a b hab ha
      have hb : b ≠ v := by
        intro he
        subst b
        exact hn ⟨a,ha.1,ha.2,hab.2.2⟩
      exact ⟨⟨hab.2.1,hb⟩,ha.2.tail ⟨ha.1,⟨hab.2.1,hb⟩,hab.2.2⟩⟩)
  exact H.1.2 rfl

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))
local notation "F" => J L q S d cv

theorem degree_of_pair [DecidableRel (F).Adj] {u v : {x : V // x ∈ S}}
    (he : (F).Adj u.val v.val)
    (pair : ∀ x : {x : V // x ∈ S}, componentOf L q S d cv x = componentOf L q S d cv u →
      x = u ∨ x = v) :
    (F).degree u.val = 1 ∧ (F).degree v.val = 1 := by
  have joined {a b : {x : V // x ∈ S}} (hab : (F).Adj a.val b.val) :
      componentOf L q S d cv a = componentOf L q S d cv b := by
    exact Subtype.ext (ConnectedComponent.sound hab.reachable)
  have dn (a b : {x : V // x ∈ S}) (hab : (F).Adj a.val b.val)
      (hp : ∀ x : {x : V // x ∈ S}, componentOf L q S d cv x = componentOf L q S d cv a →
        x = a ∨ x = b) : (F).degree a.val = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have h : (F).neighborFinset a.val = {b.val} := by
      ext w
      rw [mem_neighborFinset,mem_singleton]
      constructor
      · intro haw
        have hws := TIR3.TricolourCapacity.component_selected L q S d cv
          ((F).connectedComponentMk a.val) (by rfl) a.property
          (by exact ConnectedComponent.sound haw.symm.reachable)
        rcases hp ⟨w,hws⟩ (joined haw.symm) with hh|hh
        · exact ((F).ne_of_adj haw (congrArg Subtype.val hh).symm).elim
        · exact congrArg Subtype.val hh
      · rintro rfl
        exact hab
    rw [h,card_singleton]
  refine ⟨dn u v he pair,dn v u he.symm ?_⟩
  intro x hx
  exact (pair x (hx.trans (joined he).symm)).symm

private theorem port_three : ∀ i j k : Fin 3, j ≠ i → k ≠ i → j ≠ k →
    ∀ x : Fin 4, x = 3 ∨ x = i.castSucc ∨ x = j.castSucc ∨ x = k.castSucc := by decide
private theorem choose_ports : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide
private theorem third_port : ∀ i j : Fin 3, j ≠ i → ∃ k : Fin 3, k ≠ i ∧ j ≠ k := by decide

include hc in
theorem repeated_colour_agrees [DecidableRel (F).Adj]
    (bc : Biconn (Adjacent G))
    (ho : ∀ (v : {x : V // x ∈ S}) (i : Fin 3),
      L.port v.val i = q → (active (colour S d cv v) i).card ≤ 1)
    {u v : {x : V // x ∈ S}} (he : (F).Adj u.val v.val)
    (pair : ∀ x : {x : V // x ∈ S}, componentOf L q S d cv x = componentOf L q S d cv u →
      x = u ∨ x = v)
    (tree : (incidence (row (componentOf L q S d cv)
      (fun x => totalPal S d cv x.val))).IsTree) :
    colour S d cv u 3 = colour S d cv v 3 := by
  classical
  have ⟨dU,dV⟩ := degree_of_pair L q S d cv he pair
  obtain ⟨i,hi,huv⟩ := (physical_neighbor_iff L (keep L q S d cv) u.val v.val).mp he
  obtain ⟨l,hl,hvu⟩ := (physical_neighbor_iff L (keep L q S d cv) v.val u.val).mp he.symm
  have uLocal := degree_one_repeated_colour L q S d cv hc ho u i dU hi
  have vLocal := degree_one_repeated_colour L q S d cv hc ho v l dV hl
  have same := pair_common_palette L q S d cv hc ho he (by omega) (by omega)
  let K := componentOf L q S d cv u
  let R := row (componentOf L q S d cv) (fun x => totalPal S d cv x.val)
  have hvK : componentOf L q S d cv v = K :=
    Subtype.ext (ConnectedComponent.sound he.symm.reachable)
  have row_mem (w : {x : V // x ∈ S}) (hw : componentOf L q S d cv w = K)
      (a : Fin 3) {c : C} (h : c ∈ active (colour S d cv w) a) : c ∈ R K := by
    refine mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,?_⟩
    simpa [totalPal,w.property] using active_subset _ _ h
  have nonstar (a : Fin 3) (ha : a ≠ i) {c : C}
      (hca : c ∈ active (colour S d cv u) a) : c ≠ colour S d cv v 3 := by
    have hax : DeleteTwo u.val v.val (other L u.val a) :=
      ⟨(other_spec L u.val a).2,fun hx => ha (other_injective L u.val (hx.trans huv.symm))⟩
    obtain ⟨z,hz,hpath,hzv⟩ := reach_contact (Adjacent G) bc he.1 hax
    have hPhys : (physical G (fun _ => True)).Adj v.val z := by
      obtain ⟨hh,f,hf⟩ := hzv
      exact ⟨hh.symm,f,trivial, by rwa [pair_comm]⟩
    obtain ⟨b,_,hvb⟩ := (physical_neighbor_iff L (fun _ => True) v.val z).mp hPhys
    have hb : b ≠ l := fun heq => hz.1 (hvb.symm.trans (heq ▸ hvu))
    obtain ⟨t,ht,hbt⟩ := third_port l b hb
    let cvb := colour S d cv v t.castSucc
    have hcvb : cvb ∈ active (colour S d cv v) b := by
      simp [cvb,(vLocal.2 b t hb ht hbt).1]
    have hcz : cvb ∈ totalPal S d cv z := hvb ▸ label_at_other L S d cv hc v b hcvb
    have equal : c = cvb := by
      by_contra hn
      have no := no_join_after_pair L q S d cv hc K pair tree
        (by simpa [DeleteTwo] using hax) (by simpa [DeleteTwo] using hz)
        (row_mem u rfl a hca) (row_mem v hvK b hcvb) hn
        (label_at_other L S d cv hc u a hca) hcz
      exact no (link_mono (Adjacent G) (fun x hx => by simpa [DeleteTwo] using hx) hpath)
    rw [equal]
    exact (vLocal.2 b t hb ht hbt).2.1
  obtain ⟨j,k,hj,hk,hjk⟩ := choose_ports i
  have nearj : colour S d cv u k.castSucc ∈ active (colour S d cv u) j := by
    simp [(uLocal.2 j k hj hk hjk).1]
  have neark : colour S d cv u j.castSucc ∈ active (colour S d cv u) k := by
    simp [(uLocal.2 k j hk hj hjk.symm).1]
  have memv : colour S d cv v 3 ∈ palette (colour S d cv u) := by
    rw [same]
    exact mem_image.mpr ⟨3,mem_univ _,rfl⟩
  obtain ⟨x,_,hx⟩ := mem_image.mp memv
  rcases port_three i j k hj hk hjk x with rfl|rfl|rfl|rfl
  · exact hx
  · exact uLocal.1.trans hx
  · exact (nonstar k hk neark hx).elim
  · exact (nonstar j hj nearj hx).elim

end TIR3.RepeatedPairColour

#print axioms TIR3.RepeatedPairColour.repeated_colour_agrees
