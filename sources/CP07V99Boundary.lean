import CP07V99Dimension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Cut form of connectivity after deleting one vertex. -/
def DeleteConnected (G : Network V E) : Prop :=
  ∀ (v : V) (Q : Finset V), v ∉ Q → Q.Nonempty →
    (∃ w, w ≠ v ∧ w ∉ Q) →
      ∃ (e : E) (x y : V), x ∈ Q ∧ y ∉ Q ∧ y ≠ v ∧ x ∈ G.ends e ∧ y ∈ G.ends e

variable (G : Network V E) (S : Finset V)

noncomputable def componentVerts (q : Components G S) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ hv : v ∉ S, Quot.mk (extAdj G S) ⟨v,hv⟩ = q

theorem mem_componentVerts (q : Components G S) (v : V) :
    v ∈ componentVerts G S q ↔ ∃ hv : v ∉ S, Quot.mk (extAdj G S) ⟨v,hv⟩ = q := by
  classical
  simp [componentVerts]

theorem componentVerts_nonempty (q : Components G S) : (componentVerts G S q).Nonempty := by
  obtain ⟨v,rfl⟩ := Quot.mk_surjective q
  exact ⟨v.val,(mem_componentVerts G S _ _).mpr ⟨v.property,rfl⟩⟩

theorem neighbour_in_selected (q : Components G S) (e : E) {x y : V}
    (hx : x ∈ componentVerts G S q) (hy : y ∉ componentVerts G S q)
    (hex : x ∈ G.ends e) (hey : y ∈ G.ends e) : y ∈ S := by
  by_contra H
  obtain ⟨hxp,hxq⟩ := (mem_componentVerts G S q x).mp hx
  have hh : Quot.mk (extAdj G S) ⟨x,hxp⟩ = Quot.mk _ ⟨y,H⟩ :=
    Quot.sound ⟨e,hex,hey⟩
  exact hy ((mem_componentVerts G S q y).mpr ⟨H,hh.symm.trans hxq⟩)

theorem some_boundary_neighbour (conn : DeleteConnected G) (nk : 2 ≤ S.card)
    (q : Components G S) (v : V) (hv : v ∈ S) :
    ∃ (e : E) (x y : V), x ∈ componentVerts G S q ∧ y ∈ S ∧ y ≠ v ∧
        x ∈ G.ends e ∧ y ∈ G.ends e := by
  let Q := componentVerts G S q
  have hnot {u : V} (hu : u ∈ S) : u ∉ Q :=
    fun h => ((mem_componentVerts G S q u).mp h).choose hu
  have hex : ∃ w ∈ S, w ≠ v := by
    have H : (S.erase v).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hv]
      omega
    obtain ⟨w,hw⟩ := H
    exact ⟨w,(Finset.mem_erase.mp hw).2,(Finset.mem_erase.mp hw).1⟩
  obtain ⟨w,hw,hneq⟩ := hex
  obtain ⟨e,x,y,hx,hy,hyv,hex,hey⟩ :=
    conn v Q (hnot hv) (componentVerts_nonempty G S q) ⟨w,hneq,hnot hw⟩
  exact ⟨e,x,y,hx,neighbour_in_selected G S q e hx hy hex hey,hyv,hex,hey⟩

theorem comp_boundary_two_distinct (conn : DeleteConnected G) (nk : 2 ≤ S.card)
    (q : Components G S) :
    ∃ (e f : E) (x u y v : V), y ≠ v ∧ e ≠ f ∧
      x ∈ componentVerts G S q ∧ u ∈ componentVerts G S q ∧ y ∈ S ∧ v ∈ S ∧
      x ∈ G.ends e ∧ y ∈ G.ends e ∧ u ∈ G.ends f ∧ v ∈ G.ends f := by
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s,hs⟩ := hs
  obtain ⟨e,x,y,hx,hy,_,hxe,hye⟩ := some_boundary_neighbour G S conn nk q s hs
  obtain ⟨f,u,v,hu,hv,hn,huf,hvf⟩ := some_boundary_neighbour G S conn nk q y hy
  refine ⟨e,f,x,u,y,v,Ne.symm hn,?_,hx,hu,hy,hv,hxe,hye,huf,hvf⟩
  intro ef
  have nx := ((mem_componentVerts G S q x).mp hx).choose
  have xy : x ≠ y := fun h => nx (h.symm ▸ hy)
  have he : G.ends e = {x,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hxe,Finset.singleton_subset_iff.mpr hye⟩
    · rw [G.loopless]
      simp [xy]
  have hve : v ∈ ({x,y} : Finset V) := by simpa [← he,ef] using hvf
  rcases Finset.mem_insert.mp hve with h|h
  · exact nx (h ▸ hv)
  · exact hn (Finset.mem_singleton.mp h)

/-- The selected-side endpoints of any counted exterior edge form a singleton. -/
theorem mem_cut_of_split (e : E) {x y : V}
    (hx : x ∉ S) (hy : y ∈ S) (hxe : x ∈ G.ends e) (hye : y ∈ G.ends e) :
    e ∈ cut G S := by
  have xy : x ≠ y := fun h => hx (h.symm ▸ hy)
  have he : G.ends e = {x,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hxe,Finset.singleton_subset_iff.mpr hye⟩
    · rw [G.loopless]
      simp [xy]
  have SI : S ∩ G.ends e = {y} := by
    rw [he]
    ext p
    simp [hx,hy]
  simp [cut,SI]

noncomputable def componentCut (q : Components G S) : Finset E := by
  classical
  exact (cut G S).filter fun e => ∃ x ∈ componentVerts G S q, x ∈ G.ends e

theorem componentCut_ge_two (conn : DeleteConnected G) (nk : 2 ≤ S.card)
    (q : Components G S) : 2 ≤ (componentCut G S q).card := by
  obtain ⟨e,f,x,u,y,v,_,hef,hx,hu,hy,hv,hxe,hye,huf,hvf⟩ :=
    comp_boundary_two_distinct G S conn nk q
  have hest := mem_cut_of_split G S e ((mem_componentVerts G S q x).mp hx).choose hy hxe hye
  have hfst := mem_cut_of_split G S f ((mem_componentVerts G S q u).mp hu).choose hv huf hvf
  have HE : e ∈ componentCut G S q := by
    simpa [componentCut] using And.intro hest (show ∃ x ∈ componentVerts G S q, x ∈ G.ends e from ⟨x,hx,hxe⟩)
  have HF : f ∈ componentCut G S q := by
    simpa [componentCut] using And.intro hfst (show ∃ u ∈ componentVerts G S q, u ∈ G.ends f from ⟨u,hu,huf⟩)
  have hpair : ({e,f} : Finset E) ⊆ componentCut G S q :=
    Finset.insert_subset_iff.mpr ⟨HE,Finset.singleton_subset_iff.mpr HF⟩
  simpa [hef] using Finset.card_le_card hpair

theorem componentCut_disjoint {q r : Components G S} (hn : q ≠ r) :
    Disjoint (componentCut G S q) (componentCut G S r) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨_,x,hx,hxe⟩ : e ∈ cut G S ∧ ∃ x ∈ componentVerts G S q, x ∈ G.ends e := by
    simpa [componentCut] using he
  obtain ⟨_,y,hy,hye⟩ : e ∈ cut G S ∧ ∃ y ∈ componentVerts G S r, y ∈ G.ends e := by
    simpa [componentCut] using hf
  obtain ⟨hxo,hq⟩ := (mem_componentVerts G S q x).mp hx
  obtain ⟨hyo,hr⟩ := (mem_componentVerts G S r y).mp hy
  exact hn (hq.symm.trans ((Quot.sound ⟨e,hxe,hye⟩).trans hr))

theorem component_count_bound (conn : DeleteConnected G) (nk : 2 ≤ S.card) :
    2 * Fintype.card (Components G S) ≤ 3*S.card - 2*(inside G S).card := by
  classical
  have hu : (Finset.univ.biUnion (componentCut G S)) ⊆ cut G S := by
    intro e he
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp hq).1
  have hd : ((Finset.univ : Finset (Components G S)) : Set (Components G S)).PairwiseDisjoint (componentCut G S) :=
    fun _ _ _ _ h => componentCut_disjoint G S h
  have hu' := Finset.card_le_card hu
  rw [Finset.card_biUnion hd] at hu'
  have hb : ∑ _q : Components G S, 2 ≤ ∑ q, (componentCut G S q).card :=
    Finset.sum_le_sum (fun q _ => componentCut_ge_two G S conn nk q)
  simp [Nat.mul_comm] at hb
  have deg := local_double_count G S
  omega

end TIR2.CP07.V99
