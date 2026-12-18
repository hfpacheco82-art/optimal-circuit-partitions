import M05V70Local
import M04TopoPrune
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

def geomBudget (r : V → ℚ) : Prop :=
  ∀ U : Finset V, U.Nonempty → cutConnected G U (inside G U) →
      (∀ u ∈ U, 2 ≤ subdegree G (inside G U) u) →
        1 ≤ (∑ u ∈ U, r u) + ((cut G U).card:ℚ)/6

def directSupportPrice (r : V → ℚ) (S : Finset V) (F : Finset E) : ℚ :=
  ∑ v ∈ S, priceByDegree (r v) (subdegree G F v)

theorem direct_support_shift (r : V → ℚ) (S : Finset V) (F : Finset E)
    (hF : F ⊆ inside G S) (hpos : ∀ v ∈ S, 0 < subdegree G F v) :
    directSupportPrice G r S F =
      (∑ v ∈ S, degreePrice (r v) (subdegree G F v)) + S.card - F.card := by
  unfold directSupportPrice
  have hc : (∑ v ∈ S, (subdegree G F v:ℚ)) = 2 * F.card := by
    exact_mod_cast subgraph_handshake G S F hF
  rw [Finset.sum_congr rfl (fun v hv => price_shift _ _ (hpos v hv) (subdegree_le_three G F v))]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.sum_div]
  rw [← Finset.sum_div,hc]
  ring

theorem direct_budget_sufficient (r : V → ℚ) (hr : ∀ u, 0 ≤ r u)
    (budget : geomBudget G r) (S : Finset V) (F : Finset E)
    (hF : F ⊆ inside G S) (hne : S.Nonempty) (hconn : cutConnected G S F)
    (hpos : ∀ v ∈ S, 0 < subdegree G F v) :
    1 ≤ directSupportPrice G r S F := by
  rw [direct_support_shift G r S F hF hpos]
  have h := v63_pruned_network_bound G r hr budget S F hF hne hconn
  linarith

theorem direct_degree2_count (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S)
    (hmin : ∀ v ∈ S, 2 ≤ subdegree G F v) :
    (degClass G S F 2).card = (cut G S).card + 2*((inside G S).card-F.card) := by
  obtain ⟨hn,hs⟩ := degClass_ones_twos_threes G S F (fun v hv => by have := hmin v hv; omega)
  have hz : (degClass G S F 1).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro v hv
    simp only [degClass,Finset.mem_filter] at hv
    have := hmin v hv.1
    omega
  have h := subgraph_deficiency_cut G S F hF
  omega

theorem direct_pruned_exact (r : V → ℚ) (S : Finset V) (F : Finset E)
    (hF : F ⊆ inside G S) (hmin : ∀ v ∈ S, 2 ≤ subdegree G F v) :
    directSupportPrice G r S F =
      (∑ v ∈ S, r v)+((cut G S).card:ℚ)/6+
        (((inside G S).card-F.card : ℕ):ℚ)/3 := by
  have hp (v : V) (hv : v ∈ S) :
      priceByDegree (r v) (subdegree G F v) = r v +
          if subdegree G F v = 2 then 1/6 else 0 := by
    have h := subdegree_le_three G F v
    have hh := hmin v hv
    have hd : subdegree G F v = 2 ∨ subdegree G F v = 3 := by omega
    rcases hd with hd|hd <;> simp [priceByDegree,hd] <;> ring
  unfold directSupportPrice
  rw [Finset.sum_congr rfl hp,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (∑ v ∈ S, r v) + ((degClass G S F 2).card:ℚ) * (1/6)
      = _
  rw [direct_degree2_count G S F hF hmin]
  push_cast
  ring

/-- This is equivalence to the component-price certificate family, not to the
existence of arbitrary LP dual certificates. -/
theorem budget_iff_direct_supports (r : V → ℚ) (hr : ∀ u, 0 ≤ r u) :
    geomBudget G r ↔
      ∀ S : Finset V, ∀ F : Finset E, F ⊆ inside G S → S.Nonempty →
        cutConnected G S F →
        (∀ v ∈ S, 0 < subdegree G F v) → 1 ≤ directSupportPrice G r S F := by
  constructor
  · intro h S F hf hn hc hp
    exact direct_budget_sufficient G r hr h S F hf hn hc hp
  · intro h S hn hc hp
    have h1 := h S (inside G S) (by rfl) hn hc
      (fun v hv => by have := hp v hv; omega)
    rw [direct_pruned_exact G r S (inside G S) (by rfl) hp] at h1
    simpa using h1

theorem tight_pruned_iff (r : V → ℚ) (S : Finset V) (F : Finset E)
    (hF : F ⊆ inside G S) (hmin : ∀ v ∈ S, 2 ≤ subdegree G F v)
    (hbud : 1 ≤ (∑ v ∈ S, r v) + ((cut G S).card:ℚ)/6) :
    directSupportPrice G r S F = 1 ↔
    F = inside G S ∧ (∑ v ∈ S, r v) + ((cut G S).card:ℚ)/6 = 1 := by
  rw [direct_pruned_exact G r S F hF hmin]
  constructor
  · intro h
    have hnn : (0 : ℚ) ≤ (((inside G S).card - F.card : ℕ):ℚ) := by positivity
    have hz : (((inside G S).card - F.card : ℕ):ℚ) = 0 := by linarith
    have hn : (inside G S).card-F.card = 0 := by exact_mod_cast hz
    exact ⟨Finset.eq_of_subset_of_card_le hF (by omega),by linarith⟩
  · rintro ⟨rfl,h⟩
    simpa using h

/-- Strict leaf effect after deleting the unique edge incident to the leaf.
The one neighbor retains at most one unit less degree; the other prices are unchanged. -/
theorem strict_leaf_price_numerical (r : ℚ) (hr : 0 ≤ r) (d : Nat)
    (lo : 1 ≤ d) (hi : d ≤ 3) :
    1/6 ≤ (1/2:ℚ) + priceByDegree r d - priceByDegree r (d-1) := by
  linarith [price_deleting_one r hr d lo hi]

end TIR2.Amigo05.V70
