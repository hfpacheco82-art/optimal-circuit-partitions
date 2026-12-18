import M06V77Moments
import M06V74Face

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
namespace M06.V77

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

structure CycleEquilibrium (r : V → ℝ) where
  supports : Finset (Finset V)
  mass : Finset V → ℝ
  sat : ∀ S∈supports, saturated G r S
  nonnegative : ∀ S∈supports, 0≤mass S
  coverage : ∀ v, cover supports mass v=3
  unit : ∀ v e,e∈ports G v → outgoing G supports mass v e=1
  short : ∀ S∈supports,0<mass S → S.card=4 ∨ S.card=5
  cycleDegree : ∀ S∈supports,0<mass S → ∀ v∈S,deg G S v=2

theorem card_at_least_six (r : V → ℝ) (cap : ∀ v,r v≤1/6) (total : ∑ v,r v=1) :
    6≤Fintype.card V := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun v _ => cap v)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,total] at H
  have hh : (6:ℝ)≤Fintype.card V := by linarith
  exact_mod_cast hh

/-- Starting with the actual face variables, divide the proper weights by
    their common δ. The saturation argument then deletes all branching
    supports (after normalization), without any parity restriction (P). -/
theorem normalize_noncanonical {r : V → ℝ} (D : OptimalData G r)
    (hr : ∀ v,0<r v) (cap : ∀ v,r v≤1/6) (total : ∑ v,r v=1)
    (budget : ∀ U,eligible G U → 6≤cost G r U)
    (selector : ∀ v i,(D.localFace v).T i=1)
    (bad : ¬ Canonical G D) : Nonempty (CycleEquilibrium G r) := by
  classical
  have hn := card_at_least_six r cap total
  have hnot : Fintype.card V≠6 :=
    fun h => bad (canonical_six G D hr cap total budget h)
  obtain ⟨_,v0,hpos,_⟩ := noncanonical_obstruction G D hr cap total budget (by omega) bad
  let δ := delta (D.localFace v0)
  have dp : 0<δ := hpos
  have dn : δ≠0 := ne_of_gt dp
  have dc (v : V) : delta (D.localFace v)=δ :=
    const_delta D.localFace D.adj D.shared D.connected v v0
  let f := D.fam.erase Finset.univ
  let m : Finset V → ℝ := fun S => D.x S / δ
  have hf : ∀ S∈f,saturated G r S := by
    intro S h
    obtain ⟨hn,hs⟩ := Finset.mem_erase.mp h
    exact ⟨(D.sat S hs hn).1,hn,(D.sat S hs hn).2⟩
  have hm : ∀ S∈f,0≤m S := fun S h => div_nonneg
    (D.positiveSupport S (Finset.mem_of_mem_erase h)) dp.le
  let k := (1-D.x Finset.univ)/δ
  have hk : ∀ v,cover f m v=k := by
    intro v
    have hc := D.coverEq v
    have hq := (M06.V74.equations_of_unit_selectors G D selector v).2.1
    rw [hq,Finset.sum_filter] at hc
    have hh := Finset.sum_erase_add (f := fun S => if v∈S then D.x S else 0)
      D.fam D.coverAll
    simp only [Finset.mem_univ,if_true] at hh
    have hsum : (∑ S ∈ f, if v∈S then D.x S else 0) = 1-D.x Finset.univ := by
      change (∑ S ∈ f, if v∈S then D.x S else 0) + _ = _ at hh
      linarith
    have hmul : cover f m v = (∑ S∈f,if v∈S then D.x S else 0)/δ := by
      unfold cover
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases h : v∈S <;> simp [h,m,div_eq_mul_inv]
    rw [hmul,hsum]
  have hunit : ∀ v e,e∈ports G v → outgoing G f m v e=1 := by
    intro v e he
    obtain ⟨i,hi⟩ := D.ontoPort v e he
    have hb := ((M06.V74.equations_of_unit_selectors G D selector v).2.2 i).2.2
    rw [dc] at hb
    have hcr := D.cross v i
    rw [hi,Finset.sum_filter,hb] at hcr
    have hdecomp := Finset.sum_erase_add
      (f := fun S => if v∈S ∧ e∈cut G S then D.x S else 0) D.fam D.coverAll
    have htop : ¬ (v∈(Finset.univ : Finset V) ∧ e∈cut G (Finset.univ : Finset V)) :=
      fun h => never_crosses_univ G e h.2
    dsimp only at hdecomp
    rw [if_neg htop,add_zero] at hdecomp
    have hx : (∑ S∈f,if v∈S ∧ e∈cut G S then D.x S else 0) = δ :=
      hdecomp.trans hcr.symm
    have hmul : outgoing G f m v e =
        (∑ S∈f,if v∈S ∧ e∈cut G S then D.x S else 0)/δ := by
      unfold outgoing
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hs
      by_cases hv : v∈S
      · have heq := exit_is_a_cut G hv he
        by_cases hc : e ∈ cut G S
        · have hz := heq.mpr hc
          simp [hv,hc,hz,m,div_eq_mul_inv]
        · have hz : ¬ e ∉ inside G S := fun h => hc (heq.mp h)
          simp [hv,hc,not_not.mp hz,m]
      · simp [hv,m]
    rw [hmul,hx,div_self dn]
  obtain ⟨hk3,hBranch⟩ := no_positive_branch G r hr cap total budget f hf m hm k hk
    (unit_ports_give_total G f m hunit)
  have ntri := no_triangle_from_unit_exits G r hr cap total budget f hf m hunit
  exact ⟨⟨f,m,hf,hm,fun v => (hk v).trans hk3,hunit,
    fun S hS hM => positive_cycles_short G r hr S (hf S hS) (hBranch S hS hM) ntri,
    hBranch⟩⟩

theorem canonical_of_no_cycle_equilibrium {r : V → ℝ} (D : OptimalData G r)
    (hr : ∀ v,0<r v) (cap : ∀ v,r v≤1/6) (total : ∑ v,r v=1)
    (budget : ∀ U,eligible G U → 6≤cost G r U)
    (selector : ∀ v i,(D.localFace v).T i=1)
    (excluded : ¬ Nonempty (CycleEquilibrium G r)) : Canonical G D := by
  by_contra hb
  exact excluded (normalize_noncanonical G D hr cap total budget selector hb)

end M06.V77
