import M06V77Statement

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72 M06.V77
namespace M07.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

/-- The finite data used by the mass-defect argument; the construction from
bipolar orders is a separate graph-theoretic obligation. -/
structure OrderWitness where
  s : V
  W : Finset V
  prev : V → E
  E1 : Finset E
  prevPort : ∀ v ∈ W, prev v ∈ ports G v
  W_count : 2 * (W.card + 1) = Fintype.card V
  E1_count : 2 ≤ E1.card
  first : ∀ S, eligible G S →
    1 ≤ (if s ∈ S then 1 else 0) + (W.filter (fun v => v ∈ S ∧ prev v ∈ cut G S)).card
  partition : ∀ h : E → ℝ, (∑ e ∈ ports G s, h e) +
    (∑ v ∈ W, ((∑ e ∈ ports G v, h e) - h (prev v))) = (∑ e, h e) - ∑ e ∈ E1, h e

variable {G} {r : V → ℝ} (D : OptimalData G r)

noncomputable def H (v : V) : ℝ := ∑ i, excess (D.localFace v) i

theorem weighted_excess (cap : ∀ v, r v ≤ 1/6) (v : V) :
    6 * r v * H D v = H D v := by
  by_cases hv : r v = 1/6
  · rw [hv]
    ring
  · have hh (i : Fin 3) : excess (D.localFace v) i = 0 :=
      interior_excess (D.localFace v) _ (D.comp v) (lt_of_le_of_ne (cap v) hv) i
    simp [H,hh]

def proper : Finset (Finset V) := D.fam.erase Finset.univ

theorem proper_sat (S : Finset V) (hs : S ∈ proper D) : saturated G r S := by
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hs
  exact ⟨(D.sat S hmem hne).1,hne,(D.sat S hmem hne).2⟩

theorem cover_proper (v : V) :
    cover (proper D) D.x v = 1 - D.x Finset.univ + H D v := by
  have hc := D.coverEq v
  rw [q_eq,Finset.sum_filter] at hc
  change 1 + H D v = _ at hc
  have he := Finset.sum_erase_add (f := fun S => if v ∈ S then D.x S else 0) D.fam D.coverAll
  simp only [Finset.mem_univ,if_true] at he
  unfold cover proper
  linarith

theorem proper_exit (v : V) (i : Fin 3) :
    outgoing G (proper D) D.x v (D.sels v i) = (D.localFace v).b i := by
  rw [D.cross,Finset.sum_filter]
  unfold outgoing
  have eq (S : Finset V) : (v ∈ S ∧ D.sels v i ∉ inside G S) ↔
      (v ∈ S ∧ D.sels v i ∈ cut G S) := by
    constructor
    · exact fun ⟨h,h'⟩ => ⟨h, (exit_is_a_cut G h (D.memPort v i)).mp h'⟩
    · exact fun ⟨h,h'⟩ => ⟨h, (exit_is_a_cut G h (D.memPort v i)).mpr h'⟩
  simp_rw [eq]
  have h := Finset.sum_erase_add
    (f := fun S => if v ∈ S ∧ D.sels v i ∈ cut G S then D.x S else 0) D.fam D.coverAll
  simpa [proper,never_crosses_univ] using h

theorem sum_ports (v : V) (f : E → ℝ) :
    ∑ e ∈ ports G v, f e = ∑ i, f (D.sels v i) := by
  let em : Fin 3 ↪ E := ⟨D.sels v,D.faithful v⟩
  have he : Finset.univ.map em = ports G v := by
    ext e
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ D.memPort v i,D.ontoPort v e⟩
  rw [← he,Finset.sum_map]
  rfl

theorem sum_port_weights (h : E → ℝ) :
    (∑ v, ∑ e ∈ ports G v, h e) = 2 * ∑ e, h e := by
  calc
    _ = ∑ v, ∑ e, if v ∈ G.ends e then h e else 0 := by
      simp only [ports, Finset.sum_filter]
    _ = ∑ e, ∑ v, if v ∈ G.ends e then h e else 0 := Finset.sum_comm
    _ = ∑ e, 2 * h e := by
      apply Finset.sum_congr rfl
      intro e _
      have hh : Finset.univ.filter (fun v => v ∈ G.ends e) = G.ends e := by
        ext v
        simp
      rw [← Finset.sum_filter,hh,Finset.sum_const,G.loopless]
      norm_num [nsmul_eq_mul]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem conservation (cap : ∀ v, r v ≤ 1/6) (total : ∑ v,r v = 1)
    (s : V) :
    (∑ S ∈ proper D, D.x S) =
      1 - D.x Finset.univ + (Fintype.card V : ℝ) / 2 * delta (D.localFace s) + (∑ v,H D v)/2 := by
  let F := proper D
  let d := delta (D.localFace s)
  let a := 1 - D.x Finset.univ
  have hd v : delta (D.localFace v) = d :=
    const_delta D.localFace D.adj D.shared D.connected v s
  have split : (∑ S ∈ F, D.x S * cost G r S) =
      6 * (∑ S ∈ F, D.x S * ∑ v ∈ S,r v) + ∑ S ∈ F, D.x S * (cut G S).card := by
    unfold cost
    simp_rw [mul_add,mul_left_comm (D.x _) 6,Finset.sum_add_distrib,Finset.mul_sum]
  have ss : (∑ S ∈ F, D.x S * cost G r S) = 6 * ∑ S ∈ F, D.x S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hs
    rw [(proper_sat D S hs).2.2,mul_comm]
  rw [split,cover_moment F D.x r,cut_moment G r F (proper_sat D) D.x] at ss
  have hh (v : V) : lowMass G F D.x v = 3*d+2*H D v := by
    rw [← outgoing_partition G r F (proper_sat D),sum_ports D]
    simp_rw [show ∀ i, outgoing G F D.x v (D.sels v i) = (D.localFace v).b i from proper_exit D v,b_eq,hd]
    unfold H
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_three]
    ring
  have hc (v : V) : cover F D.x v = a + H D v := cover_proper D v
  simp_rw [hh,hc] at ss
  have hb (v : V) : 6 * (r v * (a + H D v)) = (6 * a) * r v + H D v := by
    linarith only [weighted_excess D cap v, show 6*(r v*(a+H D v)) =
        (6*a)*r v + 6*r v*H D v by ring]
  rw [Finset.mul_sum] at ss
  simp_rw [hb,Finset.sum_add_distrib,← Finset.mul_sum,total,mul_one,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at ss
  change (∑ S ∈ F, D.x S) = a + (Fintype.card V : ℝ) / 2 * d + (∑ v,H D v)/2
  linear_combination -ss / 6

theorem all_edge_excess
    (con : ∀ u i v j, D.sels u i = D.sels v j →
         (D.localFace u).T i = (D.localFace v).T j) :
    ∃ h : E → ℝ, (∀ e, 0 ≤ h e) ∧ ∀ v i, h (D.sels v i) = excess (D.localFace v) i := by
  classical
  have hex (e : E) : ∃ p : V × Fin 3, D.sels p.1 p.2 = e := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [G.loopless]; decide : 0 < (G.ends e).card)
    obtain ⟨i,hi⟩ := D.ontoPort v e ((mem_ports G v e).mpr hv)
    exact ⟨⟨v,i⟩,hi⟩
  choose p hp using hex
  refine ⟨fun e => excess (D.localFace (p e).1) (p e).2,fun e => excess_nonneg _ _,?_⟩
  intro v i
  simp only [excess,con _ _ _ _ (hp (D.sels v i))]

noncomputable def excessCount (O : OrderWitness G) (S : Finset V) : ℝ :=
  (if O.s ∈ S then 1 else 0) +
    ((O.W.filter (fun v => v ∈ S ∧ O.prev v ∈ cut G S)).card : ℝ)

theorem attribution (O : OrderWitness G) :
    (∑ S ∈ proper D, excessCount O S * D.x S) =
      cover (proper D) D.x O.s + ∑ v ∈ O.W, outgoing G (proper D) D.x v (O.prev v) := by
  unfold excessCount cover outgoing
  simp_rw [add_mul,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro S _
    by_cases h : O.s ∈ S <;> simp [h]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    have eq (v : V) (hv : v ∈ O.W) : (v ∈ S ∧ O.prev v ∉ inside G S) ↔
        (v ∈ S ∧ O.prev v ∈ cut G S) := by
      constructor
      · exact fun ⟨h,h'⟩ => ⟨h, (exit_is_a_cut G h (O.prevPort v hv)).mp h'⟩
      · exact fun ⟨h,h'⟩ => ⟨h, (exit_is_a_cut G h (O.prevPort v hv)).mpr h'⟩
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hf : O.W.filter (fun v => v ∈ S ∧ O.prev v ∉ inside G S) =
        O.W.filter (fun v => v ∈ S ∧ O.prev v ∈ cut G S) := by
      ext v
      simp only [Finset.mem_filter]
      by_cases hv : v ∈ O.W
      · simp [hv,eq v hv]
      · simp [hv]
    rw [hf]

theorem fundamental (cap : ∀ v, r v ≤ 1/6) (total : ∑ v,r v = 1)
    (h : E → ℝ) (hh : ∀ v i,h (D.sels v i) = excess (D.localFace v) i)
    (O : OrderWitness G) :
    delta (D.localFace O.s) + (∑ e ∈ O.E1,h e) +
      (∑ S ∈ proper D,(excessCount O S - 1) * D.x S) = 0 := by
  let d := delta (D.localFace O.s)
  have heq v : delta (D.localFace v) = d :=
    const_delta D.localFace D.adj D.shared D.connected v O.s
  have hp (v : V) : H D v = ∑ e ∈ ports G v,h e := by
    rw [sum_ports D]
    simp [H,hh]
  have hsum : ∑ v,H D v = 2 * ∑ e,h e := by simp_rw [hp]; exact sum_port_weights h
  have hw (v : V) (hv : v ∈ O.W) :
      outgoing G (proper D) D.x v (O.prev v) = d + ((∑ e ∈ ports G v,h e) - h (O.prev v)) := by
    obtain ⟨i,hi⟩ := D.ontoPort v _ (O.prevPort v hv)
    rw [← hi,proper_exit,b_eq,heq,hh,← hp]
    unfold H
    ring
  have Hc := conservation D cap total O.s
  rw [hsum] at Hc
  have Ha := attribution D O
  rw [cover_proper,Finset.sum_congr rfl hw,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hp] at Ha
  have hpart := O.partition h
  simp_rw [sub_mul,one_mul,Finset.sum_sub_distrib]
  have hcard : (Fintype.card V : ℝ)/2 = (O.W.card : ℝ)+1 := by
    have h : 2 * ((O.W.card : ℝ) + 1) = (Fintype.card V : ℝ) := by exact_mod_cast O.W_count
    linarith
  rw [hcard] at Hc
  change _ = 1 - D.x Finset.univ + _ * d + _ at Hc
  change d + _ + _ = _
  linarith


theorem order_kills_excess (cap : ∀ v, r v ≤ 1/6) (total : ∑ v,r v = 1)
    (h : E → ℝ) (h0 : ∀ e,0 ≤ h e)
    (hh : ∀ v i,h (D.sels v i) = excess (D.localFace v) i)
    (O : OrderWitness G) :
    delta (D.localFace O.s) = 0 ∧ ∀ e ∈ O.E1, h e = 0 := by
  let d := delta (D.localFace O.s)
  have he (v : V) : delta (D.localFace v) = d :=
    const_delta D.localFace D.adj D.shared D.connected v O.s
  have Ppos : 0 ≤ ∑ S ∈ proper D,(excessCount O S - 1) * D.x S := by
    apply Finset.sum_nonneg
    intro S hS
    apply mul_nonneg _ (D.positiveSupport _ (Finset.mem_of_mem_erase hS))
    have h := O.first S (proper_sat D S hS).1
    unfold excessCount
    by_cases hs : O.s ∈ S
    · simp [hs]
    · simp only [hs,if_false,zero_add] at h ⊢
      have hR : (1 : ℝ) ≤ ((O.W.filter (fun v => v ∈ S ∧ O.prev v ∈ cut G S)).card : ℝ) := by exact_mod_cast h
      linarith
  have hz := fundamental D cap total h hh O
  change d + _ + _ = _ at hz
  have maxEdge (e : E) : -d ≤ h e := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [G.loopless]; decide : 0 < (G.ends e).card)
    obtain ⟨i,hi⟩ := D.ontoPort v e ((mem_ports G v e).mpr hv)
    rw [← hi,hh]
    linarith [d_eq_delta_excess (D.localFace v) i,he v,(D.localFace v).d_nonneg i]
  have dp : 0 ≤ d := by
    by_contra! hneg
    have Hs := Finset.sum_le_sum (s := O.E1) (fun e _ => maxEdge e)
    rw [Finset.sum_const,nsmul_eq_mul] at Hs
    have Hc : (2 : ℝ) ≤ O.E1.card := by exact_mod_cast O.E1_count
    have Hm := mul_le_mul_of_nonneg_right Hc (show 0 ≤ -d by linarith)
    linarith
  have sumPos : 0 ≤ ∑ e ∈ O.E1,h e := Finset.sum_nonneg (fun e _ => h0 e)
  refine ⟨by linarith,?_⟩
  intro e he
  have H := Finset.single_le_sum (f := h) (fun f _ => h0 f) he
  linarith [h0 e]

theorem canonical_with_orders (cap : ∀ v, r v ≤ 1/6) (total : ∑ v,r v = 1)
    (con : ∀ u i v j,D.sels u i = D.sels v j →
      (D.localFace u).T i = (D.localFace v).T j)
    (conn : cutConnected G Finset.univ Finset.univ)
    (orders : ∀ e : E, ∃ O : OrderWitness G,e ∈ O.E1)
    (w : V) : Canonical G D := by
  obtain ⟨h,hpos,heq⟩ := all_edge_excess D con
  have hEdge (e : E) : h e = 0 := by
    obtain ⟨O,hO⟩ := orders e
    exact (order_kills_excess D cap total h hpos heq O).2 e hO
  obtain ⟨O,_⟩ := orders (D.sels w 0)
  have hd v : delta (D.localFace v) = 0 :=
    (const_delta D.localFace D.adj D.shared D.connected v O.s).trans
      (order_kills_excess D cap total h hpos heq O).1
  have hex v i : excess (D.localFace v) i = 0 := (heq v i).symm.trans (hEdge _)
  have hb (v : V) (i : Fin 3) : (D.localFace v).b i = 0 := by simp [b_eq,hd,hex]
  have hl (v : V) : (D.localFace v).l = 1 := by simp [l_eq,hd,hex]
  have hq (v : V) : (D.localFace v).q = 1 := by simp [q_eq,hex]
  have hz (S : Finset V) (hS : S ∈ D.fam) (hproper : S ≠ Finset.univ) : D.x S = 0 := by
    have hn := (D.sat S hS hproper).1.1
    obtain ⟨e,_,h⟩ := conn S (Finset.subset_univ _) hn hproper
    have hcut : e ∈ cut G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ G.ends e).card)
    obtain ⟨hv,he⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,hi⟩ := D.ontoPort v e ((mem_ports G v e).mpr he)
    by_contra hno
    have hx : 0 < D.x S := lt_of_le_of_ne (D.positiveSupport S hS) (Ne.symm hno)
    have hcross := cross_pos_of_column G D v i S hS hx hv (hi ▸ hcut)
    linarith [hb v i]
  refine ⟨fun v => ⟨hl v,?_⟩,?_,hz⟩
  · intro i
    refine ⟨by simp [d_eq_delta_excess,hd,hex],?_⟩
    have X := hex v i
    unfold excess at X
    linarith
  · have hc := D.coverEq w
    have hm : (Finset.univ : Finset V) ∈ D.fam.filter (fun S => w ∈ S) :=
      Finset.mem_filter.mpr ⟨D.coverAll,Finset.mem_univ _⟩
    rw [Finset.sum_eq_single_of_mem _ hm
      (fun S hmem hne => hz S (Finset.mem_filter.mp hmem).1 hne)] at hc
    exact hc.symm.trans (hq w)

/-- Rigidity is transferred to the original literal full LP, with real
optimization masses and an explicit rational nonnegative budget witness.
Only construction of the edge-prescribed order witnesses remains external. -/
theorem physical_value_and_unique_with_orders (L : Labelling G)
    (q : V → ℚ) (hu : eligible G Finset.univ)
    (hq : ∀ v,0 ≤ q v ∧ q v ≤ 1/6)
    (hb : geomBudget G q) (total : ∑ v,q v=1)
    (orders : ∀ e : E, ∃ O : OrderWitness G,e ∈ O.E1) :
    ∃! z : M06.Bridge.PhysicalCols L → ℝ, M06.Bridge.PhysicalFeasible L z ∧
      (∑ c, z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : M06.Bridge.PhysicalCols L → ℝ, M06.Bridge.PhysicalFeasible L w → (∑ c,w c) ≤ ∑ c,z c := by
  apply M06.Bridge.physical_value_unique_of_geometry L q hu hq hb total
  have conn : cutConnected G Finset.univ Finset.univ := by
    simpa only [allEdgesInside] using hu.2.1
  have cap : ∀ v, (q v : ℝ) ≤ 1/6 := fun v => by simpa using (Rat.cast_le (K := ℝ)).mpr (hq v).2
  have tot : ∑ v,(q v : ℝ) = 1 := by exact_mod_cast total
  obtain ⟨w,_⟩ := hu.1
  exact fun D con => canonical_with_orders D cap tot con conn orders w

theorem physical_optimum_is_partition_with_orders (L : Labelling G)
    (q : V → ℚ) (hu : eligible G Finset.univ)
    (hq : ∀ v,0 ≤ q v ∧ q v ≤ 1/6)
    (hb : geomBudget G q) (total : ∑ v,q v=1)
    (orders : ∀ e : E, ∃ O : OrderWitness G,e ∈ O.E1)
    (z : M06.Bridge.PhysicalCols L → ℝ) (hz : M06.Bridge.PhysicalFeasible L z)
    (hv : (∑ c, z c) = (Fintype.card V:ℝ) + 1) :
    (∀ a, z (M06.Bridge.physicalEquiv L (M06.Bridge.buildPartition L hu a)) = 1) ∧
    (∀ c, (∀ a, M06.Bridge.physicalEquiv L (M06.Bridge.buildPartition L hu a) ≠ c) → z c = 0) := by
  letI : Nonempty V := Nonempty.intro hu.1.choose
  let e := M06.Bridge.physicalEquiv L
  let part := M06.Bridge.buildPartition L hu
  have H := M06.Bridge.literal_unique_optimum_of_geometry L (M06.Bridge.originalMask L)
    (z ∘ e) q (fun c => c.property) Subtype.val_injective
    ((M06.Bridge.physical_feasible_iff L z).1 hz)
    hq hb hu total ((e.sum_comp z).trans hv) (by
      have conn : cutConnected G Finset.univ Finset.univ := by
        simpa only [allEdgesInside] using hu.2.1
      have cap : ∀ v, (q v : ℝ) ≤ 1/6 := fun v => by simpa using (Rat.cast_le (K := ℝ)).mpr (hq v).2
      have tot : ∑ v,(q v : ℝ) = 1 := by exact_mod_cast total
      exact fun D con => canonical_with_orders D cap tot con conn orders hu.1.choose)
    part (fun _ => rfl)
  constructor
  · intro a
    exact H.1 (part a) ⟨a,rfl⟩
  · intro c hc
    have Hc : e.symm c ∉ Set.range part := by
      rintro ⟨a,ha⟩
      exact hc a ((congrArg e ha).trans (e.apply_symm_apply c))
    simpa [e,Function.comp_def] using H.2 (e.symm c) Hc

theorem weighted_support_bound (O : OrderWitness G) (F : Finset (Finset V)) (m : Finset V → ℝ)
    (hF : ∀ S∈F, eligible G S) (hm : ∀ S∈F, 0 ≤ m S) (k : ℝ)
    (hk : ∀ v, cover F m v = k)
    (unit : ∀ v e, e∈ports G v → outgoing G F m v e = 1) :
    (∑ S ∈ F,m S) ≤ k + (Fintype.card V : ℝ)/2 - 1 := by
  have hb (S : Finset V) (hs : S∈F) : 1 ≤ excessCount O S := by
    have h := O.first S (hF S hs)
    unfold excessCount
    by_cases hmem : O.s ∈ S
    · simp [hmem]
    · simp only [hmem,if_false,zero_add] at h ⊢
      exact_mod_cast h
  have ha : (∑ S ∈ F, excessCount O S * m S) =
      cover F m O.s + ∑ v ∈ O.W, outgoing G F m v (O.prev v) := by
    unfold excessCount cover outgoing
    simp_rw [add_mul,Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro S _
      by_cases h : O.s ∈ S <;> simp [h]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have hf : O.W.filter (fun v => v ∈ S ∧ O.prev v ∉ inside G S) =
          O.W.filter (fun v => v ∈ S ∧ O.prev v ∈ cut G S) := by
        ext v
        by_cases hv : v ∈ O.W
        · by_cases hS : v ∈ S
          · simp [hv,hS,exit_is_a_cut G hS (O.prevPort v hv)]
          · simp [hS]
        · simp [hv]
      rw [hf]
  rw [hk,Finset.sum_congr rfl (fun v hv => unit v _ (O.prevPort v hv)),
    Finset.sum_const, nsmul_eq_mul,mul_one] at ha
  have hs := Finset.sum_le_sum (s := F) (fun S hS => mul_le_mul_of_nonneg_right (hb S hS) (hm S hS))
  simp only [one_mul] at hs
  have hc : 2 * ((O.W.card : ℝ) + 1) = (Fintype.card V : ℝ) := by exact_mod_cast O.W_count
  linarith

theorem saturated_unit_balance_impossible (O : OrderWitness G)
    (F : Finset (Finset V)) (m : Finset V → ℝ)
    (hF : ∀ S∈F, saturated G r S) (hm : ∀ S∈F, 0 ≤ m S) (k : ℝ)
    (hk : ∀ v, cover F m v = k)
    (unit : ∀ v e, e∈ports G v → outgoing G F m v e = 1) (total : ∑ v,r v=1) :
    False := by
  have hu v := (outgoing_partition G r F hF m v).symm.trans (unit_ports_give_total G F m unit v)
  have hlo := saturation_moment G r F hF m k hk hu total
  have hhi := weighted_support_bound O F m (fun S hS => (hF S hS).1) hm k hk unit
  linarith

#print axioms weighted_excess
#print axioms proper_sat
#print axioms cover_proper
#print axioms proper_exit
#print axioms sum_ports
#print axioms sum_port_weights
#print axioms all_edge_excess
#print axioms attribution
#print axioms conservation
#print axioms fundamental
#print axioms order_kills_excess
#print axioms canonical_with_orders
#print axioms physical_value_and_unique_with_orders
#print axioms physical_optimum_is_partition_with_orders
#print axioms weighted_support_bound
#print axioms saturated_unit_balance_impossible

end M07.V80
