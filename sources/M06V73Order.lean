import M06V73Cycles
import M06V73Moments

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
namespace M06.V73
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) {r : V → ℝ} (D : OptimalData G r)

theorem cut_not_inside (S : Finset V) (e : E) (he : e ∈ cut G S) :
    e ∉ inside G S := by
  intro hi
  have h : (S ∩ G.ends e).card = 1 := (Finset.mem_filter.mp he).2
  have h' : (S ∩ G.ends e).card = 2 := (Finset.mem_filter.mp hi).2
  omega

theorem one_exit_at_degree_two (S : Finset V) (v : V) (hv : v ∈ S)
    (hd : subdegree G (inside G S) v = 2) :
    ∃ i : Fin 3, D.sels v i ∈ cut G S ∧ ∀ j, D.sels v j ∈ cut G S → j = i := by
  obtain ⟨e,he,hc⟩ := cut_at_degree_two G S v hv hd
  obtain ⟨i,hi⟩ := D.ontoPort v _ he
  refine ⟨i,hi.symm ▸ hc,?_⟩
  intro j hj
  by_contra hn
  have hp := cut_port_erase G S v e hv he hc hd.ge
  have hm := Finset.mem_erase.mpr
    ⟨fun h => hn (D.faithful v (h.trans hi.symm)),D.memPort v j⟩
  rw [← hp] at hm
  exact cut_not_inside G S _ hj (Finset.mem_inter.mp hm).1

theorem cover_as_cross_total (v : V)
    (hdeg : ∀ S ∈ D.fam, S ≠ Finset.univ → ∀ u ∈ S, subdegree G (inside G S) u = 2) :
    (D.localFace v).q = D.x Finset.univ + ∑ i, (D.localFace v).b i := by
  classical
  have hc : ∑ i, (D.localFace v).b i =
      ∑ S ∈ D.fam.erase Finset.univ, if v ∈ S then D.x S else 0 := by
    simp_rw [D.cross,Finset.sum_filter]
    rw [Finset.sum_comm]
    have hcol (S : Finset V) (hS : S ∈ D.fam) :
        (∑ i : Fin 3, if v ∈ S ∧ D.sels v i ∈ cut G S then D.x S else 0) =
          if S ≠ Finset.univ ∧ v ∈ S then D.x S else 0 := by
      by_cases h : S = Finset.univ
      · subst S; simp [never_crosses_univ]
      by_cases hv : v ∈ S
      · obtain ⟨i,hi,hu⟩ := one_exit_at_degree_two G D S v hv (hdeg S hS h v hv)
        rw [Finset.sum_eq_single i]
        · simp [hv,hi,h]
        · intro j _ hj
          have hno : D.sels v j ∉ cut G S := fun H => hj (hu j H)
          simp [hno]
        · simp
      · simp [hv]
    rw [Finset.sum_congr rfl hcol]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_filter]
    congr 1
    ext S
    simp only [Finset.mem_filter,Finset.mem_erase]
    tauto
  rw [D.coverEq,Finset.sum_filter,hc]
  have H := Finset.sum_erase_add (f := fun S : Finset V => if v ∈ S then D.x S else 0)
    D.fam D.coverAll
  simp at H
  linarith

theorem cross_total_eq (v : VertexFace) :
    (∑ i, v.b i) = 3 * delta v + 2 * ∑ i, excess v i := by
  have hh (i : Fin 3) := b_eq v i
  simp only [Fin.sum_univ_three] at hh ⊢
  linarith [hh 0,hh 1,hh 2]

theorem coverage_eq_three_at_ten (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : Fintype.card V = 10) (hne : ¬ Canonical G D) :
    ∃ δ > 0, ∀ v, ∑ S ∈ D.fam.erase Finset.univ,
      (if v ∈ S then D.x S / δ else 0) = 3 := by
  have h6 : 6 < Fintype.card V := by omega
  obtain ⟨_,v0,hpos,_⟩ := noncanonical_obstruction G D hr cap total budget h6 hne
  let δ := delta (D.localFace v0)
  have hc v : delta (D.localFace v) = δ :=
    (const_delta D.localFace D.adj D.shared D.connected v0 v).symm
  have hs v := cover_as_cross_total G D v (every_support_two_regular_at_ten G D hr cap total budget hn hne)
  have hex v : (∑ i, excess (D.localFace v) i) = 1 - D.x Finset.univ - 3*δ := by
    linarith [hs v,q_eq (D.localFace v),cross_total_eq (D.localFace v),hc v]
  obtain ⟨u,hu⟩ := exists_interior cap total h6
  have hzero : (∑ i, excess (D.localFace u) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact interior_excess (D.localFace u) (r u) (D.comp u) hu i
  have hx : D.x Finset.univ = 1 - 3*δ := by linarith [hex u]
  have hp v : (∑ i, excess (D.localFace v) i) = 0 := by linarith [hex v]
  refine ⟨δ,hpos,?_⟩
  intro v
  classical
  have H := Finset.sum_erase_add (f := fun S : Finset V => if v ∈ S then D.x S else 0)
    D.fam D.coverAll
  simp only [Finset.mem_univ,if_true] at H
  have Hcover := D.coverEq v
  rw [Finset.sum_filter] at Hcover
  rw [← Hcover,q_eq,hp v,add_zero] at H
  have H' : (∑ S ∈ D.fam.erase Finset.univ, if v ∈ S then D.x S else 0) = 3*δ := by
    linarith
  calc
    _ = (∑ S ∈ D.fam.erase Finset.univ, if v ∈ S then D.x S else 0) / δ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> simp
    _ = 3 := by rw [H']; exact mul_div_cancel_right₀ _ (ne_of_gt hpos)

theorem canonical_order_ten (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : Fintype.card V = 10) : Canonical G D := by
  classical
  apply Classical.byContradiction
  intro hne
  have h6 : 6 < Fintype.card V := by omega
  obtain ⟨htri,_,_,_⟩ := noncanonical_obstruction G D hr cap total budget h6 hne
  obtain ⟨δ,hpos,hcov⟩ := coverage_eq_three_at_ten G D hr cap total budget hn hne
  apply (order_ten_cycle_obstruction G r (D.fam.erase Finset.univ) (fun S => D.x S / δ)
      total ?_ ?_ ?_ ?_ hcov) hn
  · intro S h
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp h
    exact (D.sat S h₂ h₁).2
  · intro S h
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp h
    have H := subgraph_handshake G S (inside G S) (Finset.Subset.refl _)
    rw [Finset.sum_congr rfl (every_support_two_regular_at_ten G D hr cap total budget hn hne S h₂ h₁)] at H
    simp only [Finset.sum_const,nsmul_eq_mul] at H
    change S.card * 2 = 2 * (inside G S).card at H
    have hc := local_double_count G S
    omega
  · intro S h
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp h
    let hdeg := every_support_two_regular_at_ten G D hr cap total budget hn hne S h₂ h₁
    obtain ⟨v,hv⟩ := (D.sat S h₂ h₁).1.1
    have hcard := subdegree_lt_component_card G S (inside G S) (Finset.Subset.refl _) hv
    have hvd := hdeg v hv
    have H := subgraph_handshake G S (inside G S) (Finset.Subset.refl _)
    rw [Finset.sum_congr rfl hdeg] at H
    simp only [Finset.sum_const,nsmul_eq_mul] at H
    change S.card * 2 = 2 * (inside G S).card at H
    apply le_of_not_gt
    intro hlt
    exact htri ⟨S,by omega,by omega⟩
  · intro S h
    exact div_nonneg (D.positiveSupport _ (Finset.mem_erase.mp h).2) hpos.le

theorem noncanonical_order_at_least_twelve (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : 6 ≤ Fintype.card V) (hne : ¬ Canonical G D) : 12 ≤ Fintype.card V := by
  have h6 : 6 < Fintype.card V := by
    by_contra! h
    exact hne (canonical_six G D hr cap total budget (by omega))
  have h10 := (pointwise_bound_size_and_tight G r total
    (local_noncanonical_price G D hr cap total budget h6 hne)).1
  have hn10 : Fintype.card V ≠ 10 := fun h => hne (canonical_order_ten G D hr cap total budget h)
  have hh := local_double_count G (Finset.univ : Finset V)
  have hc : cut G (Finset.univ : Finset V) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    exact never_crosses_univ G
  rw [hc,Finset.card_empty,Finset.card_univ,zero_add] at hh
  omega

#print axioms M06.V73.canonical_order_ten
#print axioms M06.V73.noncanonical_order_at_least_twelve
end M06.V73
