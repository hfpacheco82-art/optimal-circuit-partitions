import M08V88Cube
import M06BridgePhysical
import Mathlib.Algebra.BigOperators.Ring.Nat

open scoped BigOperators
namespace TIR2.M08.V88

/-- Unique ownership of each occurrence gives all local rows, including even ones, after
designating the unique opened component. No independence or integral-mass claim is used
for the whole face: this lemma concerns a single partition witness. -/
theorem partition_local_parity {P C : Type*} [DecidableEq C] [Fintype C]
    (owner : P → C) (opened : C) (K : Finset P) :
    let oddCols := Finset.univ.filter (fun c : C => Odd (K.filter (fun p => owner p = c)).card)
    let X := (oddCols.erase opened).card
    let Y := if opened ∈ oddCols then (1:ℕ) else 0
    X ≥ (if Odd K.card then 1-Y else Y) := by
  classical
  intro oddCols X Y
  have H : K.card = ∑ c : C, (K.filter (fun p => owner p = c)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (owner p))
  have HP : Odd K.card ↔ Odd oddCols.card := by
    rw [H]
    exact Finset.odd_sum_iff_odd_card_odd _
  by_cases ho : opened ∈ oddCols
  · have hs : oddCols.card = X + 1 := by
      exact (Finset.card_erase_add_one ho).symm
    by_cases hK : Odd K.card
    · simp [Y,ho,hK]
    · have hnot := mt HP.mpr hK
      have hh : 1 ≤ X := by
        by_contra hn
        have h0 : X = 0 := by omega
        apply hnot
        rw [hs,h0]
        decide
      simpa [Y,ho,hK] using hh
  · have hs : oddCols.card = X := by simp [X,Finset.erase_eq_of_not_mem ho]
    by_cases hK : Odd K.card
    · have hh := HP.mp hK
      rw [hs] at hh
      have hh' : 1 ≤ X := by
        by_contra hn
        have h0 : X = 0 := by omega
        simp [h0] at hh
      simpa [Y,ho,hK] using hh'
    · simp [Y,ho,hK]

theorem partition_local_absolute {P C : Type*} [DecidableEq C] [Fintype C]
    (owner : P → C) (opened : C) (K : Finset P) :
    let oddCols := Finset.univ.filter (fun c : C => Odd (K.filter (fun p => owner p = c)).card)
    let X := ((oddCols.erase opened).card:ℝ)
    let Y := if opened ∈ oddCols then (1:ℝ) else 0
    let eps := if Odd K.card then (1:ℝ) else 0
    |Y-eps| ≤ X := by
  intro oddCols X Y eps
  have h := partition_local_parity owner opened K
  change (if Odd K.card then 1 - (if opened ∈ oddCols then (1:ℕ) else 0)
    else (if opened ∈ oddCols then (1:ℕ) else 0)) ≤ (oddCols.erase opened).card at h
  by_cases m : opened ∈ oddCols <;> by_cases k : Odd K.card
  all_goals
    simp only [Y, eps, m, k, if_true, if_false] at *
    norm_num at *
    first | positivity | (dsimp [X]; exact_mod_cast (Finset.card_pos.mpr h))

/-- Ordered-price closure: from saturation of the objective nobody can pay a positive
slack, even with zero multipliers allowed elsewhere. -/
theorem price_squeeze {C E : Type*} [Fintype C] [Fintype E]
    (mass price minimum : C → ℝ) (mult cap : E → ℝ)
    (hm : ∀ c, 0 ≤ mass c) (hp : ∀ c, minimum c ≤ price c)
    (he : ∀ e, 0 ≤ mult e) (hf : ∀ e, 1 ≤ cap e)
    (h : (∑ c, mass c * (price c-minimum c)) + (∑ e, mult e * (cap e-1)) ≤ 0) :
    (∀ c, 0 < mass c → price c = minimum c) ∧ (∀ e, 0 < mult e → cap e = 1) := by
  have hC (c : C) := mul_nonneg (hm c) (sub_nonneg.mpr (hp c))
  have hE (e : E) := mul_nonneg (he e) (sub_nonneg.mpr (hf e))
  have sC := Finset.sum_nonneg (s := Finset.univ) (fun c _ => hC c)
  have sE := Finset.sum_nonneg (s := Finset.univ) (fun e _ => hE e)
  constructor
  · intro c hc
    have hc' := Finset.single_le_sum (f:=fun i => mass i*(price i-minimum i)) (fun i _ => hC i)
      (Finset.mem_univ c)
    dsimp only at hc'
    have hzero : mass c * (price c-minimum c)=0 := by linarith [hC c]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hc.ne')
  · intro e he'
    have h' := Finset.single_le_sum (f:=fun i => mult i*(cap i-1)) (fun i _ => hE i)
      (Finset.mem_univ e)
    dsimp only at h'
    have hzero : mult e * (cap e-1)=0 := by linarith [hE e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left he'.ne')

end TIR2.M08.V88
