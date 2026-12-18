import M05V70Synthesis
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

def singleTrio (v : V) : V → Mask :=
  fun x => if x = v then cornerTrio else zeroMask

theorem singleTrio_no_flag (v u : V) : localActive L (singleTrio v) u = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [local_active_card]
  by_cases h : u = v <;> simp [singleTrio,h,t,flags,cornerTrio,zeroMask]

theorem singleTrio_price (r : V → ℚ) (v : V) :
    (∑ u, localPrice (r u) (singleTrio v u)) = 1 := by
  have H (u : V) : localPrice (r u) (singleTrio v u) = if u = v then 1 else 0 := by
    by_cases h : u = v <;> simp [singleTrio,h,localPrice,pointStar,oddMult,t,s,k,flags,cornerTrio,zeroMask]
  simp [H]

theorem singleTrio_exposure (v u : V) : localY (singleTrio v u) = 0 := by
  by_cases h : u = v <;> simp [singleTrio,h,localY,t,s,flags,cornerTrio,zeroMask]

theorem isolated_nonempty_forces_trio (m : V → Mask) (hm : minimal L m)
    (v : V) (hn : m v ≠ zeroMask) (ht : t (m v) = 0) :
    m = singleTrio v := by
  have hv := ((zero_flags_masks (m v)).mp ht).resolve_left hn
  have H : singleTrio v = m := hm.2.2 (singleTrio v)
    (fun u => by by_cases h : u = v
                 · subst u; simpa [singleTrio,hv] using sub_reflexive cornerTrio
                 · simpa [singleTrio,h] using zeroMask_sub (m u))
    (fun e u _ w _ => by rw [singleTrio_no_flag L v u,singleTrio_no_flag L v w])
    ⟨v,by simp [singleTrio,cornerTrio,zeroMask]⟩
  exact H.symm

theorem outside_active_zero (m : V → Mask) (hm : minimal L m)
    (hne : (activeVertices m).Nonempty) {v : V} (hv : v ∉ activeVertices m) : m v = zeroMask := by
  by_contra hn
  have ht : t (m v) = 0 := by
    simp [activeVertices] at hv
    omega
  rw [isolated_nonempty_forces_trio L m hm v hn ht] at hne
  obtain ⟨u,hu⟩ := hne
  have h := singleTrio_no_flag L v u
  have h₀ : t (singleTrio v u) = 0 := by rw [← local_active_card L (singleTrio v) u,h,Finset.card_empty]
  simp [activeVertices,h₀] at hu

theorem min_column_price (r : V → ℚ) (hr : ∀ v, 0 ≤ r v) (hb : geomBudget G r)
    (m : V → Mask) (hm : minimal L m) : 1 ≤ ∑ v, localPrice (r v) (m v) := by
  classical
  by_cases h : (activeVertices m).Nonempty
  · have H := direct_budget_sufficient G r hr hb (activeVertices m) (activeEdges L m)
      (active_inside L m hm.1) h (active_connected_of_minimal L m hm)
      (fun v hv => by rw [active_degree L m hm.1]; simpa [activeVertices] using hv)
    apply le_trans H
    unfold directSupportPrice
    have hi := Finset.sum_le_sum (s := activeVertices m) (fun v _ => local_lower (r v) (m v))
    simp_rw [active_degree L m hm.1]
    exact hi.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => local_nonneg _ (hr v) _))
  · obtain ⟨v,hv⟩ := hm.2.1
    have ht : t (m v) = 0 := by
      by_contra hn
      exact h ⟨v,by simp [activeVertices, show 0 < t (m v) by omega]⟩
    rw [isolated_nonempty_forces_trio L m hm v hv ht,singleTrio_price]

theorem synthesis_price (r : V → ℚ) (S : Finset V) (F : Finset E)
    (hf : F ⊆ inside G S) :
    (∑ v, localPrice (r v) (synthesis L F v)) = directSupportPrice G r S F := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ S) (by
    intro v _ hv
    rw [synthesis_off L F S hf v hv]
    simp [localPrice,zeroMask,pointStar,oddMult,k,s,t,flags])]
  apply Finset.sum_congr rfl
  intro v hv
  have h : lowMask (synthesis L F v) = true := buildCheap _ _ _
  rw [(local_lower_eq_iff _ _).mpr h,synthesis_degree]

/-- Equivalence for the literal four-occurrence certificate, not all dual
certificates. Necessity synthesizes a genuine minimal circuit from a separator. -/
theorem budget_iff_direct_dual (r : V → ℚ) (hr : ∀ v, 0 ≤ r v) :
    geomBudget G r ↔ ∀ m : V → Mask, minimal L m → 1 ≤ ∑ v, localPrice (r v) (m v) := by
  constructor
  · intro hb m hm
    exact min_column_price L r hr hb m hm
  · intro h S hn hc hp
    have H := h (synthesis L (inside G S)) (synthesis_minimal L S (inside G S) (by rfl) hn hc hp)
    rw [synthesis_price L r S (inside G S) (by rfl),
      direct_pruned_exact G r S (inside G S) (by rfl) hp] at H
    simpa using H

/-- The upper half of the LP theorem, for every catalogue of genuinely minimal
columns, not a numerically enumerated table of circuits. -/
theorem direct_LP_upper {C : Type*} [Fintype C]
    (m : C → V → Mask) (z : C → ℚ) (r : V → ℚ)
    (hmin : ∀ c, minimal L (m c))
    (hz : ∀ c, 0 ≤ z c) (hr : ∀ v, 0 ≤ r v ∧ r v ≤ 1/6) (hb : geomBudget G r)
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℚ)) = 3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℚ)) = 1)
    (hpar : ∀ v, 3 ≤ parityMass m z v) :
    (∑ c, z c) ≤ (Fintype.card V:ℚ) + ∑ v, r v := by
  exact dual_value_upper m z r hz (fun v => (hr v).2) hk hs hpar (fun c =>
    min_column_price L r (fun v => (hr v).1) hb (m c) (hmin c))

end TIR2.Amigo05.V70
