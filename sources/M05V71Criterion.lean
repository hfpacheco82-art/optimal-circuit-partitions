import M05V71Rows
import M05V71Balance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

noncomputable section
open scoped BigOperators
namespace M05.V71

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  have hh := ZMod.val_lt x
  have hc := ZMod.natCast_zmod_val x
  have hz : x.val = 0 ∨ x.val = 1 := by omega
  rcases hz with h|h
  · rw [h] at hc; exact Or.inl hc.symm
  · rw [h] at hc; exact Or.inr hc.symm

theorem R_ite (x : Bit) : R x = if x = 1 then 1 else 0 := by
  rcases bit_cases x with h|h <;> simp [h,R_zero,R_one]

def bitSet {X : Type*} [Fintype X] [DecidableEq X] (g : X → Bit) : Finset X :=
  Finset.univ.filter (fun x => g x = 1)

theorem real_bit_card {X : Type*} [Fintype X] [DecidableEq X] (g : X → Bit) :
    (∑ x, R (g x)) = ((bitSet g).card : ℝ) := by
  simp_rw [R_ite, ← Finset.sum_filter]
  simp [bitSet]

theorem bit_eq_emit_bitSet {X : Type*} [Fintype X] [DecidableEq X] (g : X → Bit) :
    ∀ x, g x = if x ∈ bitSet g then 1 else 0 := by
  intro x
  rcases bit_cases (g x) with h|h <;> simp [bitSet,h]

theorem bitSum_card {X : Type*} [Fintype X] [DecidableEq X] (g : X → Bit) :
    (∑ x, g x) = (((bitSet g).card : ℕ) : Bit) := by
  conv_lhs => arg 2; ext x; rw [bit_eq_emit_bitSet g x]
  rw [← Finset.sum_filter]
  simp

def oneBit {X : Type*} [DecidableEq X] (x : X) (y : X) : Bit := if y = x then 1 else 0

theorem card_zero_bits {X : Type*} [Fintype X] [DecidableEq X] (g : X → Bit)
    (h : (bitSet g).card = 0) : g = fun _ => 0 := by
  funext x
  nth_rw 1 [bit_eq_emit_bitSet g x]
  simp [Finset.card_eq_zero.mp h]

theorem card_single_bits {X : Type*} [Fintype X] [DecidableEq X] (g : X → Bit)
    (h : (bitSet g).card = 1) : ∃ x, g = oneBit x := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
  refine ⟨x,?_⟩
  funext y
  nth_rw 1 [bit_eq_emit_bitSet g y]
  simp [hx,oneBit]

theorem bitCard_odd_or_single {X : Type*} [Fintype X] [DecidableEq X] (g : X → Bit)
    (h : (∑ x, g x) = 1) : (bitSet g).card = 1 ∨ 3 ≤ (bitSet g).card := by
  rw [bitSum_card] at h
  have hs : (bitSet g).card % 2 = 1 := by
    simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using congrArg ZMod.val h
  omega

theorem R_xor_cover (p q : Bit) : R p ≤ R (p+q) + R q := by
  rcases bit_cases p with hp|hp <;> rcases bit_cases q with hq|hq <;>
    rw [hp,hq] <;> simp [R_zero,R_one,bit_add_self]

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]

variable (vert : Half E → V)

def sBit (S : Finset V) (v : V) : Bit := if v ∈ S then 1 else 0
def eBit (S : Finset V) (e : E) : Bit := if insideEdge vert S e then 1 else 0

theorem compressed_twosingle (S : Finset V) (v : V) (e : E) :
    compressedRead vert S (oneBit v) (oneBit e) = sBit S v + eBit vert S e := by
  unfold compressedRead sBit eBit oneBit
  have h : (∑ e', if insideEdge vert S e' then (if e' = e then (1:Bit) else 0) else 0) =
      if insideEdge vert S e then 1 else 0 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; simp [hne]
    · simp
  rw [h]
  simp

theorem compressed_zeroLeft (S : Finset V) (A : E → Bit) :
    compressedRead vert S (fun _ => 0) A = ∑ e, if insideEdge vert S e then A e else 0 := by
  simp [compressedRead]

theorem compressed_univ (L : V → Bit) (A : E → Bit) :
    compressedRead vert Finset.univ L A = (∑ v, L v) + ∑ e, A e := by
  simp [compressedRead,insideEdge]

theorem R_sBit (S : Finset V) (v : V) :
    R (sBit S v) = if v ∈ S then 1 else 0 := by
  unfold sBit; split <;> simp [R_zero,R_one]

theorem R_eBit (S : Finset V) (e : E) :
    R (eBit vert S e) = if insideEdge vert S e then 1 else 0 := by
  unfold eBit; split <;> simp [R_zero,R_one]

theorem subset_sum_singleton_bound (S : I → Finset V) (u : I → ℝ) (k : ℝ)
    (hu : ∀ i, 0 ≤ u i) (v : V) (e : E)
    (cover : covering S u v = k)
    (inside : internalMass S u (vert (e,false)) (vert (e,true)) = k - 1) :
    1 ≤ ∑ j, u j * R (compressedRead vert (S j) (oneBit v) (oneBit e)) := by
  simp_rw [compressed_twosingle]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (R_xor_cover (sBit (S j) v) (eBit vert (S j) e)) (hu j))
  simp_rw [mul_add, Finset.sum_add_distrib, R_sBit, R_eBit, mul_ite, mul_one, mul_zero] at hh
  change covering S u v ≤ (∑ j, u j * R (sBit (S j) v + eBit vert (S j) e)) +
      internalMass S u (vert (e,false)) (vert (e,true)) at hh
  rw [cover,inside] at hh
  linarith

def scaledRow (S : I → Finset V) (u : I → ℝ) (k δ : ℝ) (L : V → Bit) (A : E → Bit) : ℝ :=
  (1-2*δ) * (∑ v, R (L v)) + δ * (∑ e, R (A e)) +
    δ * (∑ j, u j * R (compressedRead vert (S j) L A)) +
    (1-δ*k) * R (compressedRead vert (Finset.univ : Finset V) L A)

def ConditionP (S : I → Finset V) (u : I → ℝ) (k : ℝ) : Prop :=
  ∀ A : E → Bit, (∑ e, A e) = 1 →
    k ≤ (∑ e, R (A e)) +
      ∑ j, u j * R (compressedRead vert (S j) (fun _ => 0) A)

theorem conditionP_necessary (S : I → Finset V) (u : I → ℝ) (k δ : ℝ)
    (hδ : 0 < δ)
    (feasible : ∀ L A, (∑ e, A e) = 1 → 1 ≤ scaledRow vert S u k δ L A) :
    ConditionP vert S u k := by
  intro A hA
  have hs := feasible (fun _ => 0) A hA
  unfold scaledRow at hs
  rw [compressed_univ] at hs
  simp only [Finset.sum_const_zero, R_zero, mul_zero, zero_add, hA, R_one, mul_one] at hs
  by_contra! h
  have hm := mul_lt_mul_of_pos_left h hδ
  rw [mul_add] at hm
  linarith

theorem conditionP_sufficient (S : I → Finset V) (u : I → ℝ) (k δ : ℝ)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 4) (hTop : 0 ≤ 1-δ*k)
    (hu : ∀ i, 0 ≤ u i) (cover : ∀ v, covering S u v = k)
    (inside : ∀ e, internalMass S u (vert (e,false)) (vert (e,true)) = k - 1)
    (cond : ConditionP vert S u k) :
    ∀ L A, (∑ e, A e) = 1 → 1 ≤ scaledRow vert S u k δ L A := by
  intro L A hA
  have leftNon : 0 ≤ 1 - 2*δ := by linarith
  have hE : 0 ≤ ∑ e, R (A e) := Finset.sum_nonneg fun _ _ => R_nonneg _
  have hP : 0 ≤ ∑ j, u j * R (compressedRead vert (S j) L A) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hu j) (R_nonneg _)
  have last : 0 ≤ (1-δ*k) * R (compressedRead vert Finset.univ L A) :=
    mul_nonneg hTop (R_nonneg _)
  have hcp : (bitSet L).card = 0 ∨ (bitSet L).card = 1 ∨ 2 ≤ (bitSet L).card := by omega
  rcases hcp with hz|ho|hm
  · rw [card_zero_bits L hz]
    unfold scaledRow
    rw [compressed_univ]
    simp only [Finset.sum_const_zero, R_zero, mul_zero, zero_add, hA, R_one, mul_one]
    have hr := mul_le_mul_of_nonneg_left (cond A hA) hδ
    rw [mul_add] at hr
    linarith
  · have hL : (∑ v, R (L v)) = 1 := by rw [real_bit_card,ho]; norm_num
    have hc : (∑ v, L v) = 1 := by rw [bitSum_card,ho]; rfl
    unfold scaledRow
    rw [hL,compressed_univ,hc,hA,bit_add_self,R_zero]
    rcases bitCard_odd_or_single A hA with he|he
    · obtain ⟨v,hv⟩ := card_single_bits L ho
      obtain ⟨e,heq⟩ := card_single_bits A he
      have hh := subset_sum_singleton_bound vert S u k hu v e (cover v) (inside e)
      rw [← hv, ← heq] at hh
      have hsum : (∑ e, R (A e)) = 1 := by rw [real_bit_card,he]; norm_num
      rw [hsum]
      have hgood := mul_le_mul_of_nonneg_left hh hδ
      linarith
    · have h3 : (3:ℝ) ≤ ∑ e, R (A e) := by
        rw [real_bit_card]
        exact_mod_cast he
      have hgood := mul_le_mul_of_nonneg_left h3 hδ
      have hnon := mul_nonneg hδ hP
      linarith
  · have h2 : (2:ℝ) ≤ ∑ v, R (L v) := by
      rw [real_bit_card]
      exact_mod_cast hm
    have hgood := mul_le_mul_of_nonneg_left h2 leftNon
    have hnon := mul_nonneg hδ hP
    have hnon' := mul_nonneg hδ hE
    unfold scaledRow
    linarith

theorem conditionP_equivalent (S : I → Finset V) (u : I → ℝ) (k δ : ℝ)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 4) (hTop : 0 ≤ 1-δ*k)
    (hu : ∀ i, 0 ≤ u i) (cover : ∀ v, covering S u v = k)
    (inside : ∀ e, internalMass S u (vert (e,false)) (vert (e,true)) = k - 1) :
    (∀ L A, (∑ e, A e) = 1 → 1 ≤ scaledRow vert S u k δ L A) ↔
      ConditionP vert S u k :=
  ⟨conditionP_necessary vert S u k δ hδ,
    conditionP_sufficient vert S u k δ hδ.le hδ2 hTop hu cover inside⟩

end M05.V71
