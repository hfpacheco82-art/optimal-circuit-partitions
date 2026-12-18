import CP07V99Boundary

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (S : Finset V)

abbrev QuotientVertex (G : Network V E) (S : Finset V) := {v : V // v ∈ S} ⊕ Components G S

def quotientVertex (v : V) : QuotientVertex G S :=
  if hv : v ∈ S then .inl ⟨v,hv⟩ else .inr (Quot.mk _ ⟨v,hv⟩)

theorem quotientVertex_surjective : Function.Surjective (quotientVertex G S) := by
  rintro (v|q)
  · exact ⟨v.val,by simp [quotientVertex,v.property]⟩
  · obtain ⟨v,rfl⟩ := Quot.mk_surjective q
    exact ⟨v.val,by simp [quotientVertex,v.property]⟩

theorem quotientVertex_inl_iff {a : {v : V // v ∈ S}} {v : V} :
    quotientVertex G S v = .inl a ↔ v = a.val := by
  by_cases hv : v ∈ S
  · simp [quotientVertex,hv,Subtype.ext_iff]
  · have hne : v ≠ a.val := fun h => hv (h.symm ▸ a.property)
    simp [quotientVertex,hv,hne]

def QuotientEdge (u w : QuotientVertex G S) : Prop :=
  ∃ (e : E) (x y : V), x ∈ G.ends e ∧ y ∈ G.ends e ∧
    quotientVertex G S x = u ∧ quotientVertex G S y = w

/-- Connectivity after deleting a selected vertex descends to the component
quotient. The proof lifts the putative cut and does not assume edge simplicity
on the quotient or realizability of an arbitrary quotient census. -/
theorem quotient_delete_connected (hc : DeleteConnected G)
    (a : {v : V // v ∈ S}) (Q : Set (QuotientVertex G S))
    (ha : Sum.inl a ∉ Q) (hQ : Q.Nonempty)
    (hw : ∃ w : QuotientVertex G S, w ≠ Sum.inl a ∧ w ∉ Q) :
    ∃ (x y : QuotientVertex G S), x ∈ Q ∧ y ∉ Q ∧ y ≠ Sum.inl a ∧ QuotientEdge G S x y := by
  classical
  let R : Finset V := Finset.univ.filter fun v => quotientVertex G S v ∈ Q
  have H (v : V) : v ∈ R ↔ quotientVertex G S v ∈ Q := by simp [R]
  have hna : a.val ∉ R := by
    intro ht
    have hh := (H a.val).mp ht
    rw [(quotientVertex_inl_iff G S).mpr rfl] at hh
    exact ha hh
  have hR : R.Nonempty := by
    obtain ⟨q,hq⟩ := hQ
    obtain ⟨v,rfl⟩ := quotientVertex_surjective G S q
    exact ⟨v,(H v).mpr hq⟩
  obtain ⟨w,hwne,hwo⟩ := hw
  obtain ⟨v,rfl⟩ := quotientVertex_surjective G S w
  have hvne : v ≠ a.val := fun hh => hwne ((quotientVertex_inl_iff G S).mpr hh)
  obtain ⟨e,x,y,hx,hy,hya,hxe,hye⟩ :=
    hc a.val R hna hR ⟨v,hvne,fun hv => hwo ((H v).mp hv)⟩
  exact ⟨quotientVertex G S x,quotientVertex G S y,(H x).mp hx,hy ∘ (H y).mpr,
    fun h => hya ((quotientVertex_inl_iff G S).mp h),⟨e,x,y,hxe,hye,rfl,rfl⟩⟩

noncomputable def componentPorts (q : Components G S) (v : V) : Finset E :=
  ports G v ∩ componentCut G S q

def internalPorts (v : V) : Finset E :=
  ports G v ∩ inside G S

theorem componentPorts_card_le (q : Components G S) (v : V) :
    (componentPorts G S q v).card ≤ 3 := by
  have h := Finset.card_le_card (Finset.inter_subset_left :
    componentPorts G S q v ⊆ ports G v)
  simpa [ports,G.cubic] using h

theorem cut_has_exterior {e : E} (he : e ∈ cut G S) : ∃ x ∈ G.ends e, x ∉ S := by
  have h : (S ∩ G.ends e).card = 1 := by simpa [cut] using he
  by_contra hn
  push_neg at hn
  have hi : S ∩ G.ends e = G.ends e := Finset.inter_eq_right.mpr hn
  rw [hi,G.loopless] at h
  omega

theorem component_counts_positive_twice (hc : DeleteConnected G) (nk : 2 ≤ S.card)
    (q : Components G S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      0 < (componentPorts G S q x).card ∧ 0 < (componentPorts G S q y).card := by
  obtain ⟨e,f,u,v,x,y,hxy,_,hu,hv,hx,hy,hue,hxe,hvf,hyf⟩ :=
    comp_boundary_two_distinct G S hc nk q
  refine ⟨x,hx,y,hy,hxy,Finset.card_pos.mpr ⟨e,?_⟩,Finset.card_pos.mpr ⟨f,?_⟩⟩
  · refine Finset.mem_inter.mpr ⟨(mem_ports G x e).mpr hxe,?_⟩
    have he := mem_cut_of_split G S e ((mem_componentVerts G S q u).mp hu).choose hx hue hxe
    simp [componentCut,he]
    exact ⟨u,hu,hue⟩
  · refine Finset.mem_inter.mpr ⟨(mem_ports G y f).mpr hyf,?_⟩
    have hf := mem_cut_of_split G S f ((mem_componentVerts G S q v).mp hv).choose hy hvf hyf
    simp [componentCut,hf]
    exact ⟨v,hv,hvf⟩

theorem internal_or_cut (v : V) (hv : v ∈ S) (e : E) (he : e ∈ ports G v) :
    e ∈ inside G S ∨ e ∈ cut G S := by
  have hve := (mem_ports G v e).mp he
  have hlow : 0 < (S ∩ G.ends e).card := Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨hv,hve⟩⟩
  have H := Finset.card_le_card (Finset.inter_subset_right : S ∩ G.ends e ⊆ G.ends e)
  rw [G.loopless] at H
  have K : (S ∩ G.ends e).card = 2 ∨ (S ∩ G.ends e).card = 1 := by omega
  simpa [inside,cut] using K

theorem quotient_census (v : V) (hv : v ∈ S) :
    ∑ q, (componentPorts G S q v).card = 3 - (internalPorts G S v).card := by
  classical
  let F : QuotientVertex G S → Finset E :=
    fun a => match a with
      | .inl _ => internalPorts G S v
      | .inr q => componentPorts G S q v
  let D : Finset (QuotientVertex G S) := insert (.inl ⟨v,hv⟩) (Finset.univ.map Function.Embedding.inr)
  have heq : D.biUnion F = ports G v := by
    ext e
    constructor
    · intro he
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
      cases j <;> exact (Finset.mem_inter.mp hj).1
    · intro he
      rcases internal_or_cut G S v hv e he with hi|hc
      · exact Finset.mem_biUnion.mpr ⟨.inl ⟨v,hv⟩,Finset.mem_insert_self _ _,Finset.mem_inter.mpr ⟨he,hi⟩⟩
      · obtain ⟨x,hxe,hxo⟩ := cut_has_exterior G S hc
        let q : Components G S := Quot.mk _ ⟨x,hxo⟩
        have hq : x ∈ componentVerts G S q :=
          (mem_componentVerts G S q x).mpr ⟨hxo,rfl⟩
        refine Finset.mem_biUnion.mpr ⟨.inr q,Finset.mem_insert_of_mem ?_,Finset.mem_inter.mpr ⟨he,?_⟩⟩
        · exact Finset.mem_map.mpr ⟨q,Finset.mem_univ _,rfl⟩
        · exact Finset.mem_filter.mpr ⟨hc,⟨x,hq,hxe⟩⟩
  have hd : (D : Set (QuotientVertex G S)).PairwiseDisjoint F := by
    intro a ha b hb hn
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have Ha : a = ⟨v,hv⟩ := by simpa [D] using ha
        have Hb : b = ⟨v,hv⟩ := by simpa [D] using hb
        exact (hn (by rw [Ha,Hb])).elim
      | inr b =>
        apply Finset.disjoint_left.mpr
        intro e h1 h2
        have I : e ∈ inside G S := (Finset.mem_inter.mp h1).2
        have C : e ∈ cut G S := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1
        simp [inside,cut] at I C
        omega
    | inr a =>
      cases b with
      | inl b =>
        apply Finset.disjoint_left.mpr
        intro e h1 h2
        have I : e ∈ inside G S := (Finset.mem_inter.mp h2).2
        have C : e ∈ cut G S := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).1
        simp [inside,cut] at I C
        omega
      | inr b =>
        apply Finset.disjoint_left.mpr
        intro e h1 h2
        exact Finset.disjoint_left.mp (componentCut_disjoint G S
          (fun h => hn (congrArg Sum.inr h))) (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hj := Finset.card_biUnion hd
  rw [heq] at hj
  have hex : Sum.inl (⟨v,hv⟩ : {v : V // v ∈ S}) ∉
      (Finset.univ : Finset (Components G S)).map Function.Embedding.inr := by simp
  simp only [ports,G.cubic,D,Finset.sum_insert hex,Finset.sum_map,Function.Embedding.inr_apply,F] at hj
  omega

end TIR2.CP07.V99
