import M05V70Conservation
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

theorem direct_degree_nonneg (r : ℚ) (hr : 0 ≤ r) (d : Nat) :
    0 ≤ priceByDegree r d := by
  unfold priceByDegree
  split_ifs <;> linarith

/-- A nonempty union of positive-degree components pays at least the minimum
for any one component; find it by splitting a failed connectivity constraint. -/
theorem direct_disconnected_bound (r : V→ℚ) (hr : ∀ v, 0 ≤ r v) (hb : geomBudget G r)
    (S : Finset V) (F : Finset E) (hf : F⊆inside G S) (hn : S.Nonempty)
    (hp : ∀ v∈S, 0<subdegree G F v) : 1 ≤ directSupportPrice G r S F := by
  classical
  suffices H : ∀ n : Nat, ∀ T : Finset V, ∀ K : Finset E, T.card=n →
      K⊆inside G T → T.Nonempty → (∀ v∈T, 0<subdegree G K v) →
      1 ≤ directSupportPrice G r T K from H S.card S F rfl hf hn hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T K hT hK hne hpos
    by_cases h : cutConnected G T K
    · exact direct_budget_sufficient G r hr hb T K hK hne h hpos
    · unfold cutConnected at h
      push_neg at h
      obtain ⟨U,hU,hUn,hUT,hu⟩ := h
      let J := K ∩ inside G U
      have hh (v : V) (hv : v∈U) : subdegree G J v = subdegree G K v := by
        unfold subdegree J
        congr 1
        ext e
        simp only [Finset.mem_inter]
        constructor
        · tauto
        · rintro ⟨ha,hb'⟩
          refine ⟨⟨ha,?_⟩,hb'⟩
          have hvE := (mem_ports G v e).mp hb'
          have hb₁ := Finset.card_pos.mpr (show (U ∩ G.ends e).Nonempty from
            ⟨v,Finset.mem_inter.mpr ⟨hv,hvE⟩⟩)
          have hb₂ := Finset.card_le_card (Finset.inter_subset_right : U ∩ G.ends e ⊆ G.ends e)
          have hc := hu e ha
          rw [G.loopless] at hb₂
          simp only [inside,Finset.mem_filter,Finset.mem_univ,true_and]
          omega
      have huC : U.card < n := by
        rw [← hT]
        exact Finset.card_lt_card (ssubset_of_subset_of_ne hU hUT)
      have h₁ := ih U.card huC U J rfl (Finset.inter_subset_right) hUn
        (fun v hv => by rw [hh v hv]; exact hpos v (hU hv))
      unfold directSupportPrice at h₁ ⊢
      have H : ∑ v∈U, priceByDegree (r v) (subdegree G J v) =
          ∑ v∈U, priceByDegree (r v) (subdegree G K v) :=
        Finset.sum_congr rfl fun v hv => by rw [hh v hv]
      exact h₁.trans (H.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hU
        (fun v _ _ => direct_degree_nonneg _ (hr v) _)))

def singleDisagreement (m : V → Mask) (e : E) (x : V) : Prop :=
  (∀ v, e ∈ localActive L m v ↔ v=x) ∧
  ∀ f : E, f ≠ e → ∀ u ∈ G.ends f, ∀ v ∈ G.ends f,
    f ∈ localActive L m u ↔ f ∈ localActive L m v

theorem residual_degree (m : V → Mask) (e : E) (x : V)
    (h : singleDisagreement L m e x) (v : V) :
    subdegree G ((activeEdges L m).erase e) v = t (m v) - (if v=x then 1 else 0) := by
  classical
  have H : ((activeEdges L m).erase e) ∩ ports G v = (localActive L m v).erase e := by
    ext f
    constructor
    · intro hd
      obtain ⟨ha,hp⟩ := Finset.mem_inter.mp hd
      obtain ⟨hn,hb⟩ := Finset.mem_erase.mp ha
      obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_erase.mpr ⟨hn,(h.2 f hn u (local_active_end L m u hu) v
        ((mem_ports G v f).mp hp)).mp hu⟩
    · intro he
      obtain ⟨hne,ha⟩ := Finset.mem_erase.mp he
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne,
        Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,ha⟩⟩,
          (mem_ports G v f).mpr (local_active_end L m v ha)⟩
  unfold subdegree
  rw [H]
  by_cases hv : v=x
  · rw [if_pos hv,Finset.card_erase_of_mem ((h.1 v).mpr hv),local_active_card]
  · have hh : e ∉ localActive L m v := fun hh => hv ((h.1 v).mp hh)
    rw [if_neg hv,Nat.sub_zero,Finset.erase_eq_of_not_mem hh,local_active_card]

theorem residual_without_degree_one (r : V → ℚ) (hr : ∀ v, 0 ≤ r v) (hb : geomBudget G r)
    (m : V → Mask) (e : E) (x : V) (h : singleDisagreement L m e x)
    (he : ¬ ∃ v, t (m v)=1) : 2/3 ≤ ∑ v, localPrice (r v) (m v) := by
  classical
  let F := (activeEdges L m).erase e
  let S : Finset V := Finset.univ.filter (fun v => 0 < subdegree G F v)
  have htx : 1 ≤ t (m x) := by
    have H : e∈localActive L m x := (h.1 x).mpr rfl
    have Hc := Finset.card_pos.mpr ⟨e,H⟩
    rw [local_active_card] at Hc
    omega
  have hx : 2 ≤ t (m x) := by
    have hnt : t (m x) ≠ 1 := fun ht => he ⟨x,ht⟩
    omega
  have hf : F ⊆ inside G S := by
    intro f hf
    apply (mem_inside_iff_endpoints G).mpr
    intro v hv
    have hf' : f ∈ F ∩ ports G v := Finset.mem_inter.mpr ⟨hf,(mem_ports G v f).mpr hv⟩
    have H := Finset.card_pos.mpr ⟨f,hf'⟩
    simpa [S,subdegree] using H
  have hn : S.Nonempty := by
    refine ⟨x,?_⟩
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,F,residual_degree L m e x h,if_pos rfl,ite_true]
    omega
  have H := direct_disconnected_bound r hr hb S F hf hn
    (fun v hv => (Finset.mem_filter.mp hv).2)
  have hu : ∑ v ∈ S, priceByDegree (r v) (subdegree G F v) =
      ∑ v, priceByDegree (r v) (subdegree G F v) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have h0 : subdegree G F v = 0 := by simp [S] at hv; omega
    simp [h0,priceByDegree]
  unfold directSupportPrice at H
  rw [hu] at H
  have hs (v : V) (_ : v∈(Finset.univ : Finset V)) :
      priceByDegree (r v) (subdegree G F v) ≤ localPrice (r v) (m v) +
        if v=x then (1:ℚ)/3 else 0 := by
    unfold F
    rw [residual_degree L m e x h]
    by_cases hv : v=x
    · subst v
      simp only [if_pos rfl,ite_true]
      have hl := local_lower (r x) (m x)
      have hd := price_deleting_one (r x) (hr x) (t (m x)) htx (flag_bound (m x))
      linarith
    · simpa [hv] using local_lower (r v) (m v)
  have hh := Finset.sum_le_sum hs
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
  linarith

theorem residual_half_unit (r : V → ℚ) (hr : ∀ v, 0 ≤ r v) (hb : geomBudget G r)
    (m : V → Mask) (e : E) (x : V) (h : singleDisagreement L m e x) :
    1/2 ≤ ∑ v, localPrice (r v) (m v) := by
  classical
  by_cases he : ∃ v, t (m v)=1
  · obtain ⟨u,hu⟩ := he
    have H := local_lower (r u) (m u)
    simp [priceByDegree,hu] at H
    norm_num at H
    exact H.trans (Finset.single_le_sum (f := fun v => localPrice (r v) (m v))
      (fun v _ => local_nonneg _ (hr v) _) (Finset.mem_univ u))
  · linarith [residual_without_degree_one L r hr hb m e x h he]

theorem residual_equality_shape (r : V → ℚ) (hr : ∀ v, 0 < r v) (hb : geomBudget G r)
    (m : V → Mask) (e : E) (x : V) (h : singleDisagreement L m e x)
    (eq : (∑ v, localPrice (r v) (m v)) = 1/2) :
    t (m x) = 1 ∧ lowMask (m x) = true ∧
      (∀ v≠x, m v = zeroMask) ∧ (∑ v, localY (m v)) = 2 := by
  classical
  have he : ∃ v, t (m v)=1 := by
    by_cases h' : ∃ v, t (m v)=1
    · exact h'
    · have hL := residual_without_degree_one L r (fun v => (hr v).le) hb m e x h h'
      exfalso
      linarith
  obtain ⟨u,hu⟩ := he
  have hLocal := local_lower (r u) (m u)
  have heq : priceByDegree (r u) (t (m u)) = 1/2 := by rw [hu]; norm_num [priceByDegree]
  rw [heq] at hLocal
  have hrest := Finset.sum_erase_add (Finset.univ : Finset V)
    (fun v => localPrice (r v) (m v)) (Finset.mem_univ u)
  have hn : 0 ≤ ∑ v ∈ (Finset.univ : Finset V).erase u, localPrice (r v) (m v) :=
    Finset.sum_nonneg fun v _ => local_nonneg _ (hr v).le _
  have hz : (∑ v ∈ (Finset.univ : Finset V).erase u, localPrice (r v) (m v)) = 0 := by
    linarith
  have hoff (v : V) (hv : v≠u) : m v = zeroMask := by
    have hS := Finset.single_le_sum (s := (Finset.univ : Finset V).erase u)
      (f := fun v => localPrice (r v) (m v)) (fun v _ => local_nonneg _ (hr v).le _)
      (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩)
    by_contra ht
    have hp := positive_nonempty (r v) (hr v) (m v) ht
    linarith
  have hxu : x=u := by
    by_contra hn
    have ha := (h.1 x).mpr rfl
    have H : localActive L m x = localActive L (fun _ => zeroMask) x := by simp [localActive,hoff x hn]
    rw [H,local_active_zero] at ha
    exact Finset.not_mem_empty _ ha
  subst u
  refine ⟨hu,(local_lower_eq_iff _ _).mp (by rw [heq]; linarith),hoff,?_⟩
  have hY (v : V) : localY (m v) = if v=x then 2 else 0 := by
    by_cases h : v=x
    · subst v; simpa using (local_exposure (m x)).2.1 hu
    · rw [if_neg h,hoff v h]
      decide
  simp [hY]

end TIR2.Amigo05.V70
