import M05V70Conservation
import M05V70Prune
import M04TopoSmall
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

def strictProperBudget (G : Network V E) (r : V → ℚ) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → cutConnected G U (inside G U) →
      (∀ u ∈ U, 2 ≤ subdegree G (inside G U) u) →
        1 < (∑ u ∈ U, r u) + ((cut G U).card:ℚ)/6

theorem support_price_le_column (r : V → ℚ) (hr : ∀ v, 0 ≤ r v)
    (m : V → Mask) (hm : minimal L m) :
    directSupportPrice G r (activeVertices m) (activeEdges L m) ≤ ∑ v, localPrice (r v) (m v) := by
  unfold directSupportPrice
  have H := Finset.sum_le_sum (s := activeVertices m) (fun v _ => local_lower (r v) (m v))
  simp_rw [active_degree L m hm.1]
  exact H.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun v _ _ => local_nonneg _ (hr v) _))

theorem tight_lowers (r : V → ℚ) (hr : ∀ v, 0 ≤ r v) (hb : geomBudget G r)
    (m : V → Mask) (hm : minimal L m) (hne : (activeVertices m).Nonempty)
    (ht : (∑ v, localPrice (r v) (m v)) = 1) :
    ∀ v ∈ activeVertices m, lowMask (m v) = true := by
  classical
  have h := direct_budget_sufficient G r hr hb (activeVertices m) (activeEdges L m)
    (active_inside L m hm.1) hne (active_connected_of_minimal L m hm)
    (fun v hv => by rw [active_degree L m hm.1]; simpa [activeVertices] using hv)
  unfold directSupportPrice at h
  simp_rw [active_degree L m hm.1] at h
  have H (v : V) (_ : v∈activeVertices m) :
      0 ≤ localPrice (r v) (m v) - priceByDegree (r v) (t (m v)) :=
    sub_nonneg.mpr (local_lower _ _)
  have heq : ∑ v ∈ activeVertices m, localPrice (r v) (m v) = 1 := by
    rw [← ht]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    rw [outside_active_zero L m hm hne hv]
    simp [localPrice,zeroMask,k,s,t,flags]
  intro v hv
  have hh := Finset.single_le_sum H hv
  rw [Finset.sum_sub_distrib,heq] at hh
  have h0 := H v hv
  exact (local_lower_eq_iff _ _).mp (by linarith)

theorem low_three_is_star (m : Mask) (ht : t m = 3) (hm : lowMask m = true) : m = starMask := by
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;>
    simp_all [t,flags,lowMask,k,starMask]

theorem allEdgesInside : inside G (Finset.univ : Finset V) = Finset.univ := by
  ext e
  exact iff_of_true ((mem_inside_iff_endpoints G).mpr (Finset.subset_univ _)) (Finset.mem_univ _)

theorem tight_columns_strict (r : V → ℚ) (hr : ∀ v, 0 ≤ r v) (hb : geomBudget G r)
    (hb' : strictProperBudget G r)
    (m : V → Mask) (hm : minimal L m) (ht : (∑ v, localPrice (r v) (m v)) = 1) :
    (∃ v, m = singleTrio v) ∨ (m = fun _ => starMask) ∨
      ((activeVertices m).card = 2 ∧ ∀ v ∈ activeVertices m, t (m v) = 1) := by
  classical
  by_cases hn : (activeVertices m).Nonempty
  · have hf := active_inside L m hm.1
    have hc := active_connected_of_minimal L m hm
    have hd (v : V) (hv : v∈activeVertices m) : 0 < subdegree G (activeEdges L m) v := by
      rw [active_degree L m hm.1]
      simpa [activeVertices] using hv
    have hp := support_price_le_column L r hr m hm
    rw [ht] at hp
    by_cases h : 2 < (activeVertices m).card
    · have hmin := tight_no_leaf_large G r hr hb _ _ hf hc h hd hp
      have hconn : cutConnected G (activeVertices m) (inside G (activeVertices m)) := by
        intro U hU hUne hne
        obtain ⟨e,he,hcross⟩ := hc U hU hUne hne
        exact ⟨e,hf he,hcross⟩
      have hm' : ∀ v∈activeVertices m, 2≤subdegree G (inside G (activeVertices m)) v :=
        fun v hv => (hmin v hv).trans (subdegree_mono G v hf)
      have hh := direct_budget_sufficient G r hr hb _ _ hf hn hc hd
      have heq : directSupportPrice G r (activeVertices m) (activeEdges L m)=1 := le_antisymm hp hh
      obtain ⟨hF,hB⟩ := (tight_pruned_iff G r _ _ hf hmin (hb _ hn hconn hm')).mp heq
      have hV : activeVertices m = Finset.univ := by
        by_contra ht'
        have hh := hb' _ hn ht' hconn hm'
        linarith
      have hEU : activeEdges L m = Finset.univ := by
        rw [hF,hV,allEdgesInside (G := G)]
      right; left
      funext v
      have hv : v ∈ activeVertices m := by rw [hV]; simp
      apply low_three_is_star _ _ (tight_lowers L r hr hb m hm hn ht v hv)
      rw [← active_degree L m hm.1 v,hEU]
      unfold subdegree
      simpa [ports] using G.cubic v
    · right; right
      obtain ⟨v,hv⟩ := hn
      have Hv := subdegree_lt_component_card G (activeVertices m) (activeEdges L m) hf hv
      have hs : (activeVertices m).card = 2 := by have := hd v hv; omega
      exact ⟨hs, fun u hu => by
        have h₀ := subdegree_lt_component_card G (activeVertices m) (activeEdges L m) hf hu
        rw [← active_degree L m hm.1 u]; have := hd u hu; omega⟩
  · obtain ⟨v,hv⟩ := hm.2.1
    have H : t (m v) = 0 := by
      by_cases h : t (m v) = 0
      · exact h
      · exact (hn ⟨v,by simp [activeVertices, show 0 < t (m v) by omega]⟩).elim
    exact Or.inl ⟨v,isolated_nonempty_forces_trio L m hm v hv H⟩

theorem exposure_two_leaves {C : Type*} [Fintype C] (m : C → V → Mask) (c : C)
    (hcard : (activeVertices (m c)).card = 2)
    (hd : ∀ v ∈ activeVertices (m c), t (m c v) = 1) :
    exposure m c = 4 := by
  have hv (v : V) :
      3 * (s (m c v):ℚ) - (t (m c v):ℚ) = if v ∈ activeVertices (m c) then 2 else 0 := by
    by_cases hh : v ∈ activeVertices (m c)
    · rw [if_pos hh,star_parity (m c v),hd v hh]; norm_num
    · have hh' : t (m c v) = 0 := by simp [activeVertices] at hh; omega
      rw [if_neg hh,star_parity (m c v),hh']; norm_num
  unfold exposure
  simp_rw [hv]
  rw [← Finset.sum_filter]
  norm_num [hcard]

theorem strict_optimum_partition_support {C : Type*} [Fintype C]
    (m : C → V → Mask) (z : C → ℚ) (r : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hz : ∀ c, 0 ≤ z c)
    (hr : ∀ v, 0 ≤ r v ∧ r v < 1/6) (hb : geomBudget G r)
    (hb' : strictProperBudget G r)
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℚ)) = 3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℚ)) = 1)
    (hpar : ∀ v, 3 ≤ parityMass m z v)
    (he : (∑ c, z c) = (Fintype.card V:ℚ) + ∑ v, r v) :
    ∀ c, 0 < z c → (∃ v, m c = singleTrio v) ∨ (m c = fun _ => starMask) := by
  have hrp := fun v => (hr v).1
  obtain ⟨hSat,hT⟩ := tight_and_saturated m z r hz (fun v => (hr v).2) hk hs hpar
    (fun c => min_column_price L r hrp hb (m c) (hmin c)) he
  have hC (c : C) (hc : 0 < z c) := tight_columns_strict L r hrp hb hb' (m c) (hmin c) (hT c hc)
  have hY (c : C) (hc : 0 < z c) : 0 ≤ exposure m c := by
    rcases hC c hc with ⟨v,hv⟩ | he | ⟨hn,hd⟩
    · unfold exposure
      rw [hv]
      apply Finset.sum_nonneg
      intro u _
      by_cases h : u=v <;> simp [singleTrio,h,t,s,flags,cornerTrio,zeroMask]
    · unfold exposure
      rw [he]
      simp [starMask,t,s,flags]
    · rw [exposure_two_leaves m c hn hd]
      norm_num
  intro c hc
  rcases hC c hc with H | H | ⟨hn,hd⟩
  · exact Or.inl H
  · exact Or.inr H
  · have hpos : 0 < exposure m c := by rw [exposure_two_leaves m c hn hd]; norm_num
    exact False.elim (hc.ne' (exposure_excludes m z hz hs hSat hY c hpos))

end TIR2.Amigo05.V70
