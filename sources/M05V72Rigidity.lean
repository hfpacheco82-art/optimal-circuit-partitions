import M05V72Triangles
import M05V72Face

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M05.V72

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

structure OptimalData (r : V → ℝ) where
  localFace : V → VertexFace
  sels : V → Fin 3 → E
  faithful : ∀ v, Function.Injective (sels v)
  memPort : ∀ v i, sels v i ∈ ports G v
  ontoPort : ∀ v e, e ∈ ports G v → ∃ i, sels v i = e
  adj : V → V → Prop
  connected : ∀ u v, Relation.EqvGen adj u v
  shared : ∀ u v, adj u v → ∃ i j, (localFace u).d i = (localFace v).d j ∧
      (localFace u).T i = (localFace v).T j
  fam : Finset (Finset V)
  coverAll : Finset.univ ∈ fam
  x : Finset V → ℝ
  positiveSupport : ∀ S ∈ fam, 0 ≤ x S
  sat : ∀ S ∈ fam, S ≠ Finset.univ → eligible G S ∧ cost G r S = 6
  cross : ∀ v i, (localFace v).b i =
    ∑ S ∈ fam.filter (fun S => v ∈ S ∧ sels v i ∈ cut G S), x S
  coverEq : ∀ v, (localFace v).q = ∑ S ∈ fam.filter (fun S => v ∈ S), x S
  comp : ∀ v i, (1/12-r v/2)*((localFace v).T i - 1) = 0

def Canonical {r : V → ℝ} (D : OptimalData G r) : Prop :=
  (∀ v, (D.localFace v).l = 1 ∧ ∀ i, (D.localFace v).d i = 0 ∧ (D.localFace v).T i = 1) ∧
  D.x Finset.univ = 1 ∧
  ∀ S ∈ D.fam, S ≠ Finset.univ → D.x S = 0

variable {r : V → ℝ} (D : OptimalData G r)

theorem never_crosses_univ (e : E) : e ∉ cut G (Finset.univ : Finset V) := by
  simp [cut,G.loopless]

theorem cut_zero_if_block_const (S A : Finset V) {e : E}
    (he : G.ends e ⊆ A) (hh : A ⊆ S ∨ Disjoint A S) : e ∉ cut G S := by
  intro hc
  have hc' : (S ∩ G.ends e).card = 1 := (Finset.mem_filter.mp hc).2
  rcases hh with h|h
  · rw [Finset.inter_eq_right.mpr (he.trans h),G.loopless] at hc'
    omega
  · have hh : S ∩ G.ends e = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro v hv
      exact Finset.disjoint_left.mp h (he (Finset.mem_inter.mp hv).2) (Finset.mem_inter.mp hv).1
    rw [hh,Finset.card_empty] at hc'
    omega

theorem cross_pos_of_column (v : V) (i : Fin 3) (S : Finset V)
    (hS : S ∈ D.fam) (hx : 0 < D.x S) (hv : v ∈ S) (he : D.sels v i ∈ cut G S) :
    0 < (D.localFace v).b i := by
  rw [D.cross]
  apply hx.trans_le
  apply Finset.single_le_sum (f := D.x)
  · intro U hU
    exact D.positiveSupport _ (Finset.mem_filter.mp hU).1
  · exact Finset.mem_filter.mpr ⟨hS,hv,he⟩

theorem triangle_anchor (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v, r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (A : Finset V) (hA : eligible G A) (ha : A.card = 3) (he : (inside G A).card = 3)
    {v : V} (hv : v ∈ A) :
    delta (D.localFace v) = 0 ∧ ∀ i, (D.localFace v).b i = 0 := by
  have hroom := hA.2.2 v hv
  obtain ⟨e,he0⟩ := Finset.card_pos.mp (show 0 < (inside G A ∩ ports G v).card by
    change 0 < subdegree G (inside G A) v
    omega)
  obtain ⟨f,hf0⟩ := Finset.card_pos.mp (show 0 < ((inside G A ∩ ports G v).erase e).card by
    have H := Finset.card_erase_add_one he0
    change 2 ≤ (inside G A ∩ ports G v).card at hroom
    omega)
  have hf1 := Finset.mem_of_mem_erase hf0
  obtain ⟨i,hi⟩ := D.ontoPort v e (Finset.mem_inter.mp he0).2
  obtain ⟨j,hj⟩ := D.ontoPort v f (Finset.mem_inter.mp hf1).2
  have hne : i ≠ j := by
    rintro rfl
    exact (Finset.ne_of_mem_erase hf0) (hj.symm.trans hi)
  have hb (k : Fin 3) (hk : D.sels v k ∈ inside G A) : (D.localFace v).b k = 0 := by
    rw [D.cross]
    apply Finset.sum_eq_zero
    intro S hS
    obtain ⟨hmem,_,hcut⟩ := Finset.mem_filter.mp hS
    exfalso
    by_cases h : S = Finset.univ
    · exact never_crosses_univ G _ (h ▸ hcut)
    obtain ⟨hs,hsat⟩ := D.sat S hmem h
    have hsplit := triangle_indivisible G r hr cap total budget S A h hs hsat hA ha he
    exact cut_zero_if_block_const G S A ((mem_inside_iff_endpoints G).mp hk) hsplit hcut
  obtain ⟨hd,_,hoz⟩ := anchoring (D.localFace v) i j hne
    (hb i (hi ▸ (Finset.mem_inter.mp he0).1)) (hb j (hj ▸ (Finset.mem_inter.mp hf1).1))
  exact ⟨hd,fun k => (hoz k).2.1⟩

theorem boundary_has_port (S : Finset V) {v : V} (hb : v ∈ degClass G S (inside G S) 2) :
    ∃ i, v ∈ S ∧ D.sels v i ∈ cut G S := by
  simp only [degClass,Finset.mem_filter] at hb
  have h3 := G.cubic v
  change (ports G v).card = 3 at h3
  have hN : (ports G v \ (inside G S ∩ ports G v)).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro hh
    have hg := Finset.card_le_card hh
    change (ports G v).card ≤ subdegree G (inside G S) v at hg
    omega
  obtain ⟨e,he⟩ := hN
  obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp he
  have hent : v ∈ G.ends e := (mem_ports G v e).mp hp
  have hc : e ∈ cut G S := by
    have hs : (S ∩ G.ends e).Nonempty := ⟨v,Finset.mem_inter.mpr ⟨hb.1,hent⟩⟩
    have hcz := Finset.card_pos.mpr hs
    have hmax := Finset.card_le_card (Finset.inter_subset_right : S ∩ G.ends e ⊆ G.ends e)
    rw [G.loopless] at hmax
    have hneq : (S ∩ G.ends e).card ≠ 2 := by
      intro h
      exact hn (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hp⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  obtain ⟨i,hi⟩ := D.ontoPort v e hp
  exact ⟨i,hb.1,hi ▸ hc⟩

theorem canonical_of_delta_zero (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v, r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (v0 : V) (h0 : delta (D.localFace v0) = 0) : Canonical G D := by
  have dz (v : V) : delta (D.localFace v) = 0 :=
    (const_delta D.localFace D.adj D.shared D.connected v v0).trans h0
  have hz : ∀ S ∈ D.fam, S ≠ Finset.univ → D.x S = 0 := by
    intro S hS hp
    by_contra hno
    have hx : 0 < D.x S := lt_of_le_of_ne (D.positiveSupport S hS) (Ne.symm hno)
    obtain ⟨hs,hsat⟩ := D.sat S hS hp
    have paid : ∀ v ∈ degClass G S (inside G S) 2, r v = 1/6 := by
      intro v hv
      by_contra hne
      have hlt : r v < 1/6 := lt_of_le_of_ne (cap v) hne
      have hEx : ∀ i, excess (D.localFace v) i = 0 :=
        interior_excess (D.localFace v) (r v) (D.comp v) hlt
      obtain ⟨i,hi,he⟩ := boundary_has_port G D S hv
      have hb := b_eq (D.localFace v) i
      simp [dz,hEx] at hb
      exact (ne_of_gt (cross_pos_of_column G D v i S hS hx hi he)) hb
    obtain ⟨h3,he3,hc⟩ := boundary_paid_at_max_only G r hr cap total budget S hp hs hsat paid
    have hcard := boundary_as_degree_two G S hs
    have hh : (degClass G S (inside G S) 2).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v,hv⟩ := hh
    obtain ⟨i,hiv,he⟩ := boundary_has_port G D S hv
    have hz' := (triangle_anchor G D hr cap total budget S hs h3 he3 hiv).2 i
    exact (ne_of_gt (cross_pos_of_column G D v i S hS hx hiv he)) hz'
  have allb (v : V) (i : Fin 3) : (D.localFace v).b i = 0 := by
    rw [D.cross]
    apply Finset.sum_eq_zero
    intro S hS
    obtain ⟨hm,_,he⟩ := Finset.mem_filter.mp hS
    apply hz S hm
    rintro rfl
    exact never_crosses_univ G _ he
  have loc (v : V) := no_local_excess_if_no_crossing (D.localFace v) (dz v) (allb v)
  refine ⟨fun v => ⟨(loc v).1,(loc v).2.2⟩,?_ , hz⟩
  have hcov := D.coverEq v0
  have hm : (Finset.univ : Finset V) ∈ D.fam.filter (fun S => v0 ∈ S) :=
    Finset.mem_filter.mpr ⟨D.coverAll,Finset.mem_univ _⟩
  rw [Finset.sum_eq_single_of_mem _ hm
    (fun S hm' hs => hz S (Finset.mem_filter.mp hm').1 hs)] at hcov
  exact hcov.symm.trans (loc v0).2.1

theorem canonical_if_triangle (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v, r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (A : Finset V) (hA : eligible G A) (ha : A.card = 3) (he : (inside G A).card = 3) :
    Canonical G D := by
  obtain ⟨v,hv⟩ := hA.1
  exact canonical_of_delta_zero G D hr cap total budget v (triangle_anchor G D hr cap total budget A hA ha he hv).1

theorem exists_interior (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v, r v = 1) (hn : 6 < Fintype.card V) :
    ∃ v, r v < 1/6 := by
  by_contra h
  push_neg at h
  have he (v : V) : r v = 1/6 := le_antisymm (cap v) (h v)
  simp_rw [he] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  have hc : (6 : ℝ) < Fintype.card V := by exact_mod_cast hn
  linarith

theorem canonical_if_uncut (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v, r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : 6 < Fintype.card V) (v : V) (i : Fin 3)
    (excluded : ∀ S, S ≠ Finset.univ → eligible G S → cost G r S = 6 →
      D.sels v i ∉ cut G S) : Canonical G D := by
  have hb : (D.localFace v).b i = 0 := by
    rw [D.cross]
    apply Finset.sum_eq_zero
    intro S h
    obtain ⟨hm,_,he⟩ := Finset.mem_filter.mp h
    exfalso
    by_cases h : S = Finset.univ
    · exact never_crosses_univ G _ (h ▸ he)
    · exact excluded S h (D.sat S hm h).1 (D.sat S hm h).2 he
  obtain ⟨w,hw⟩ := exists_interior cap total hn
  have hz := interior_excess (D.localFace w) (r w) (D.comp w) hw 0
  have hd := delta_nonneg_of_zero_excess (D.localFace w) 0 hz
  have hd' := const_delta D.localFace D.adj D.shared D.connected v w
  exact canonical_of_delta_zero G D hr cap total budget v (single_anchor_of_nonneg _ i (by rwa [hd']) hb)

theorem canonical_six (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v, r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hsix : Fintype.card V = 6) : Canonical G D := by
  have fixed (v : V) : r v = 1/6 := by
    have hv : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
    have hs := Finset.sum_erase_add (f := r) Finset.univ hv
    have hrem := Finset.sum_le_sum (s := Finset.univ.erase v) (fun u _ => cap u)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hv,Finset.card_univ,hsix] at hrem
    norm_num at hrem
    linarith [cap v]
  by_cases hh : ∃ S ∈ D.fam, S ≠ Finset.univ
  · obtain ⟨S,hS,hp⟩ := hh
    obtain ⟨hE,hC⟩ := D.sat S hS hp
    have h3 := eligible_card_ge G S hE
    have hcut := (saturated_complement_core G r hr cap total budget S hp hC).1
    unfold cost at hC
    simp_rw [fixed] at hC
    simp only [Finset.sum_const,nsmul_eq_mul] at hC
    have h3R : (3 : ℝ) ≤ S.card := by exact_mod_cast h3
    have hcutR : (3 : ℝ) ≤ (cut G S).card := by exact_mod_cast hcut
    have hv3 : S.card = 3 := by
      have H : (S.card : ℝ) = 3 := by linarith
      exact_mod_cast H
    have he3 : (cut G S).card = 3 := by
      have H : ((cut G S).card : ℝ) = 3 := by linarith
      exact_mod_cast H
    have ha := local_double_count G S
    exact canonical_if_triangle G D hr cap total budget S hE hv3 (by omega)
  · push_neg at hh
    have hv : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hv
    have hb (i : Fin 3) : (D.localFace v).b i = 0 := by
      rw [D.cross]
      apply Finset.sum_eq_zero
      intro S h
      obtain ⟨hm,_,he⟩ := Finset.mem_filter.mp h
      exfalso
      exact never_crosses_univ G _ ((hh S hm) ▸ he)
    have hz := (anchoring (D.localFace v) 0 1 (by decide) (hb 0) (hb 1)).1
    exact canonical_of_delta_zero G D hr cap total budget v hz

theorem positive_delta_forces_two_sided_coverage (v0 : V)
    (hδ : 0 < delta (D.localFace v0)) :
    ∀ v i, ∃ S ∈ D.fam, S ≠ Finset.univ ∧ 0 < D.x S ∧ v ∈ S ∧ D.sels v i ∈ cut G S := by
  intro v i
  have hD := const_delta D.localFace D.adj D.shared D.connected v0 v
  have hb : 0 < (D.localFace v).b i := (hD ▸ hδ).trans_le (b_ge_delta _ _)
  rw [D.cross] at hb
  by_contra hh
  have hz : (∑ S ∈ D.fam.filter (fun S => v ∈ S ∧ D.sels v i ∈ cut G S),D.x S) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    obtain ⟨hm,hv,he⟩ := Finset.mem_filter.mp hS
    have hp : S ≠ Finset.univ := by
      rintro rfl
      exact never_crosses_univ G _ he
    have hnl : ¬ 0 < D.x S := fun hx => hh ⟨S,hm,hp,hx,hv,he⟩
    exact le_antisymm (le_of_not_gt hnl) (D.positiveSupport S hm)
  linarith

end M05.V72
