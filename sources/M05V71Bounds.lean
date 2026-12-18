import M05V71Criterion
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open scoped BigOperators
namespace M05.V71

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]

variable (vert : Half E → V)

theorem compressed_zeroLeft_single (S : Finset V) (e : E) :
    compressedRead vert S (fun _ => 0) (oneBit e) = eBit vert S e := by
  rw [compressed_zeroLeft]
  unfold oneBit eBit
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem single_edge_P_equality (S : I → Finset V) (u : I → ℝ) (k : ℝ)
    (e : E) (h : internalMass S u (vert (e,false)) (vert (e,true)) = k - 1) :
    (∑ e', R (oneBit e e')) +
      (∑ j, u j * R (compressedRead vert (S j) (fun _ => 0) (oneBit e))) = k := by
  simp_rw [compressed_zeroLeft_single,R_eBit,mul_ite,mul_one,mul_zero]
  have hsum : (∑ e', R (oneBit e e')) = 1 := by
    unfold oneBit
    simp_rw [apply_ite R, R_one,R_zero]
    simp
  rw [hsum]
  change 1 + internalMass S u (vert (e,false)) (vert (e,true)) = k
  rw [h]; ring

theorem conditionP_short_test (S : I → Finset V) (u : I → ℝ) (k : ℝ)
    (hu : ∀ i, 0 ≤ u i)
    (inside : ∀ e, internalMass S u (vert (e,false)) (vert (e,true)) = k-1) :
    ConditionP vert S u k ↔
      ∀ A : E → Bit, (∑ e, A e) = 1 →
        3 ≤ (bitSet A).card → ((bitSet A).card : ℝ) < k →
          k ≤ (∑ e, R (A e)) +
            ∑ j, u j * R (compressedRead vert (S j) (fun _ => 0) A) := by
  constructor
  · intro h A hA _ _
    exact h A hA
  · intro h A hA
    rcases bitCard_odd_or_single A hA with hs|hb
    · obtain ⟨e,he⟩ := card_single_bits A hs
      rw [he,single_edge_P_equality vert S u k e (inside e)]
    · by_cases hk : ((bitSet A).card : ℝ) < k
      · exact h A hA hb hk
      · have ht : 0 ≤ ∑ j, u j * R (compressedRead vert (S j) (fun _ => 0) A) :=
          Finset.sum_nonneg fun j _ => mul_nonneg (hu j) (R_nonneg _)
        rw [real_bit_card]
        linarith

def exitCount (S : Finset V) (v : V) : Nat :=
  ((ports vert v).filter (fun p => vert (flip p) ∉ S)).card

theorem k_lower_three (S : I → Finset V) (u : I → ℝ) (k : ℝ)
    (hu : ∀ i, 0 ≤ u i) (v : V) (hp : (ports vert v).card = 3)
    (cover : covering S u v = k)
    (oneExit : ∀ j, v ∈ S j → exitCount vert (S j) v ≤ 1)
    (balanced : ∀ p ∈ ports vert v, crossing S u v (vert (flip p)) = 1) : 3 ≤ k := by
  have h₁ : (∑ p ∈ ports vert v, crossing S u v (vert (flip p))) = (3:ℝ) := by
    rw [Finset.sum_congr rfl balanced]
    simp [hp]
  rw [← h₁, ← cover]
  unfold crossing covering
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hv : v ∈ S j
  · simp only [hv, true_and, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hx : ((exitCount vert (S j) v : ℕ) : ℝ) ≤ 1 := by exact_mod_cast oneExit j hv
    have := mul_le_mul_of_nonneg_right hx (hu j)
    simpa [exitCount] using this
  · simp [hv]

def cutHalfCount (S : Finset V) : Nat :=
  (Finset.univ.filter fun p : Half E => vert p ∈ S ∧ vert (flip p) ∉ S).card

theorem sum_weighted_boundaries (S : I → Finset V) (u : I → ℝ)
    (balanced : ∀ p : Half E, crossing S u (vert p) (vert (flip p)) = 1) :
    (∑ j, u j * (cutHalfCount vert (S j) : ℝ)) = 2 * Fintype.card E := by
  have hq : (∑ p : Half E, crossing S u (vert p) (vert (flip p))) =
      (2 : ℝ) * Fintype.card E := by
    simp_rw [balanced]
    simp [Half, mul_comm, Fintype.card_prod]
  rw [← hq]
  unfold crossing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_comm _ _

theorem sum_weighted_covers (S : I → Finset V) (u : I → ℝ) (k : ℝ)
    (r : V → ℝ) (hr : ∑ v, r v = 1)
    (cover : ∀ v, covering S u v = k) :
    (∑ j, u j * (∑ v ∈ S j, r v)) = k := by
  have hq : (∑ v, r v * covering S u v) = k := by
    simp_rw [cover]
    rw [← Finset.sum_mul,hr,one_mul]
  rw [← hq]
  unfold covering
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem k_upper_n_half (S : I → Finset V) (u : I → ℝ) (k : ℝ)
    (r : V → ℝ) (hr : ∑ v, r v = 1) (hu : ∀ i, 0 ≤ u i)
    (tally : 2 * Fintype.card E = 3 * Fintype.card V)
    (cover : ∀ v, covering S u v = k)
    (balanced : ∀ p : Half E, crossing S u (vert p) (vert (flip p)) = 1)
    (tight : ∀ j, (∑ v ∈ S j, r v) + (cutHalfCount vert (S j) : ℝ)/6 = 1)
    (mincut : ∀ j, 3 ≤ cutHalfCount vert (S j)) :
    k ≤ (Fintype.card V : ℝ)/2 := by
  have hc := sum_weighted_covers S u k r hr cover
  have hδ := sum_weighted_boundaries vert S u balanced
  have ht : (∑ j, u j * ((∑ v ∈ S j, r v) + (cutHalfCount vert (S j) : ℝ)/6)) = ∑ j, u j * 1 :=
    Finset.sum_congr rfl (fun j _ => congrArg (fun z : ℝ => u j * z) (tight j))
  have hex : (∑ j, u j * ((cutHalfCount vert (S j) : ℝ)/6)) =
      (∑ j, u j * (cutHalfCount vert (S j) : ℝ))/6 := by
    simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
  simp_rw [mul_add,Finset.sum_add_distrib,mul_one] at ht
  rw [hc,hex,hδ] at ht
  have hb (j : I) : (∑ v ∈ S j, r v) ≤ 1/2 := by
    have hm : (3:ℝ) ≤ (cutHalfCount vert (S j) : ℝ) := by exact_mod_cast mincut j
    linarith [tight j]
  have hp := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun j _ => mul_le_mul_of_nonneg_left (hb j) (hu j))
  rw [hc,← Finset.sum_mul] at hp
  have htally : (2:ℝ) * Fintype.card E = 3*Fintype.card V := by exact_mod_cast tally
  rw [htally] at ht
  linarith

end M05.V71
