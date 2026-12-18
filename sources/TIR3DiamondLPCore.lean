import TIR3DiamondParity

open scoped Classical BigOperators
open TIR3.DiamondParity
namespace TIR3.DiamondLPCore
variable {P I J : Type*} [Fintype P] [DecidableEq P] [Fintype I] [Fintype J]
variable (C : I → Finset P) (C₂ : J → Finset (P ⊕ New)) (D : Finset P)
variable (embed : I ⊕ Fin 4 ↪ J)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000

def Feasible {P I : Type*} [DecidableEq P] [Fintype I] (A : I → Finset P) (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧
  (∀ p, ∑ i, w i * (if p ∈ A i then 1 else 0) = 1) ∧
  ∀ H : Finset P, Odd H.card → 1 ≤ ∑ i, w i * (if Odd ((H ∩ A i).card) then 1 else 0)

def Supported (w : J → ℝ) : Prop := ∀ j, j ∉ Set.range embed → w j = 0

noncomputable def push (z : I → ℝ) (j : J) : ℝ :=
  if h : j ∈ Set.range embed then Sum.elim z (fun _ => 1) h.choose else 0

theorem push_in (z : I → ℝ) (x : I ⊕ Fin 4) : push embed z (embed x) = Sum.elim z (fun _ => 1) x := by
  have h : embed x ∈ Set.range embed := ⟨x,rfl⟩
  rw [push,dif_pos h,embed.injective h.choose_spec]

theorem push_supported (z : I → ℝ) : Supported embed (push embed z) :=
  fun j h => dif_neg h

theorem sum_supported (w : J → ℝ) (h : Supported embed w) (f : J → ℝ) :
    (∑ j, w j * f j) = ∑ k : I ⊕ Fin 4, w (embed k) * f (embed k) := by
  let g (j : J) := w j * f j
  change (∑ j, g j) = ∑ k : I ⊕ Fin 4, g (embed k)
  rw [← Finset.sum_map Finset.univ embed g]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  show w j * f j = 0
  rw [h j (by simpa using hj),zero_mul]

theorem sum_push (z : I → ℝ) (f : J → ℝ) :
    (∑ j, push embed z j * f j) =
      (∑ i, z i * f (embed (.inl i))) + ∑ a, f (embed (.inr a)) := by
  rw [sum_supported embed _ (push_supported embed z),Fintype.sum_sum_type]
  simp [push_in]

variable (left : ∀ i, C₂ (embed (.inl i)) = lift D (C i))
variable (right : ∀ a, C₂ (embed (.inr a)) = (∅ : Finset P).disjSum (trio a))

include left right in
theorem lift_feasible (z : I → ℝ) (hz : Feasible C z) (hD : Odd D.card)
    (mass : ∑ i, z i * (if hit D (C i) = 1 then 1 else 0) = 1) : Feasible C₂ (push embed z) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases h : j ∈ Set.range embed
    · obtain ⟨k,rfl⟩ := h
      cases k with
      | inl i => simpa [push_in] using hz.1 i
      | inr a => simp [push_in]
    · rw [push_supported embed z j h]
  · intro p
    rw [sum_push]
    cases p with
    | inl p => simpa [left,right,lift] using hz.2.1 p
    | inr p =>
      by_cases h : p.2 = 3
      · have m (i : I) : (Sum.inr p ∈ C₂ (embed (.inl i))) ↔ hit D (C i) = 1 := by
          by_cases j : hit D (C i) = 1 <;> simp [left,lift,h,j]
        simpa [m,right,h] using mass
      · have a (i : I) : (if Sum.inr p ∈ C₂ (embed (.inl i)) then (1:ℝ) else 0) = 0 := by
          by_cases j : hit D (C i) = 1 <;> simp [left,lift,h,j]
        simp [a,right,h,Finset.sum_ite_eq']
  · intro H oddH
    rw [sum_push]
    rcases odd_row_repair D hD H oddH with ⟨a,ha⟩|⟨hodd,eq⟩
    · have A : 0 ≤ ∑ i, z i * (if Odd ((H ∩ C₂ (embed (.inl i))).card) then 1 else 0) :=
        Finset.sum_nonneg (fun i _ => by split <;> simp [hz.1])
      have B : 1 ≤ ∑ a, (if Odd ((H ∩ C₂ (embed (.inr a))).card) then (1:ℝ) else 0) := by
        apply le_trans _ (Finset.single_le_sum (fun a _ => by split <;> norm_num) (Finset.mem_univ a))
        rw [right]; exact le_of_eq (if_pos ha).symm
      linarith
    · have A := hz.2.2 (repair D H) hodd
      have B : 0 ≤ ∑ a, (if Odd ((H ∩ C₂ (embed (.inr a))).card) then (1:ℝ) else 0) :=
        Finset.sum_nonneg (fun a _ => by split <;> norm_num)
      refine (le_trans A ?_)
      rw [show (∑ i, z i * (if Odd (((repair D H) ∩ C i).card) then 1 else 0)) =
        ∑ i, z i * (if Odd ((H ∩ C₂ (embed (.inl i))).card) then 1 else 0) by
          apply Finset.sum_congr rfl; intro i _; rw [left]; congr 1; exact if_congr (eq (C i)).symm rfl rfl]
      linarith

include left right in
theorem pull_feasible (w : J → ℝ) (hw : Feasible C₂ w) (hs : Supported embed w) :
    Feasible C (fun i => w (embed (.inl i))) ∧ ∀ a, w (embed (.inr a)) = 1 := by
  classical
  have sumE (f : J → ℝ) :
      (∑ j, w j * f j) =
        (∑ i, w (embed (.inl i)) * f (embed (.inl i))) + ∑ a, w (embed (.inr a)) * f (embed (.inr a)) := by
    rw [sum_supported embed w hs,Fintype.sum_sum_type]
  refine ⟨⟨fun i => hw.1 _,fun p => ?_,fun H hH => ?_⟩,fun a => ?_⟩
  · have H := hw.2.1 (.inl p)
    rw [sumE] at H
    simpa [left,right,lift] using H
  · let HH : Finset (P ⊕ New) := H.disjSum ∅
    have oddHH : Odd HH.card := by simpa [HH,Finset.card_disjSum] using hH
    have H' := hw.2.2 HH oddHH
    rw [sumE] at H'
    have A (A : Finset P) (B : Finset New) : (HH ∩ A.disjSum B).card = (H ∩ A).card := by
      have E : HH ∩ A.disjSum B = (H ∩ A).disjSum (∅ : Finset New) := by
        ext (p|p) <;> simp [HH]
      simp [E,Finset.card_disjSum]
    simpa only [left,right,lift,A,Finset.empty_inter,Finset.inter_empty,Finset.card_empty,show ¬ Odd (0 : ℕ) by decide,if_false,mul_zero,
      Finset.sum_const_zero,add_zero] using H'
  · have H := hw.2.1 (.inr (a,0))
    rw [sumE] at H
    have A (i : I) : (Sum.inr (a,0) : P ⊕ New) ∉ C₂ (embed (.inl i)) := by
      rw [left,lift,Finset.inr_mem_disjSum]
      split <;> simp
    simpa [A,right,Finset.sum_ite_eq] using H

def Extreme {P I : Type*} [DecidableEq P] [Fintype I] (A : I → Finset P) (z : I → ℝ) : Prop :=
  Feasible A z ∧ ∀ x y : I → ℝ, ∀ a : ℝ, 0 < a → a < 1 →
    Feasible A x → Feasible A y → (∀ i, z i = a * x i + (1-a) * y i) → x = z ∧ y = z

include left right in
theorem lift_extreme (z : I → ℝ) (hz : Extreme C z) (hD : Odd D.card)
    (mass : ∑ i, z i * (if hit D (C i) = 1 then 1 else 0) = 1) : Extreme C₂ (push embed z) := by
  classical
  refine ⟨lift_feasible C C₂ D embed left right z hz.1 hD mass,?_⟩
  intro x y a ap a1 xf yf eq
  have supp (j : J) (hj : j ∉ Set.range embed) : x j = 0 ∧ y j = 0 := by
    have E := eq j
    rw [push_supported embed z j hj] at E
    have p := mul_nonneg ap.le (xf.1 j)
    have q := mul_nonneg (by linarith : 0 ≤ 1-a) (yf.1 j)
    constructor
    · by_contra h
      have g := mul_pos ap (lt_of_le_of_ne (xf.1 j) (Ne.symm h))
      linarith
    · by_contra h
      have g := mul_pos (by linarith : 0 < 1-a) (lt_of_le_of_ne (yf.1 j) (Ne.symm h))
      linarith
  have xs : Supported embed x := fun j h => (supp j h).1
  have ys : Supported embed y := fun j h => (supp j h).2
  have X := pull_feasible C C₂ D embed left right x xf xs
  have Y := pull_feasible C C₂ D embed left right y yf ys
  have H := hz.2 (fun i => x (embed (.inl i))) (fun i => y (embed (.inl i))) a ap a1 X.1 Y.1
    (fun i => by simpa [push_in] using eq (embed (.inl i)))
  constructor <;> funext j <;> by_cases hj : j ∈ Set.range embed
  · obtain ⟨k,rfl⟩ := hj
    cases k with
    | inl i => simpa [push_in] using congrFun H.1 i
    | inr i => simpa [push_in] using X.2 i
  · rw [xs j hj,push_supported embed z j hj]
  · obtain ⟨k,rfl⟩ := hj
    cases k with
    | inl i => simpa [push_in] using congrFun H.2 i
    | inr i => simpa [push_in] using Y.2 i
  · rw [ys j hj,push_supported embed z j hj]

include left right in
theorem lift_extreme_on (P₁ : (I → ℝ) → Prop) (P₂ : (J → ℝ) → Prop)
    (pullCond : ∀ w, Supported embed w → P₂ w → P₁ (fun i => w (embed (.inl i))))
    (z : I → ℝ) (hF : Feasible C z)
    (hz : ∀ x y : I → ℝ, ∀ a : ℝ, 0 < a → a < 1 →
      Feasible C x → Feasible C y → P₁ x → P₁ y →
      (∀ i, z i = a * x i + (1-a) * y i) → x = z ∧ y = z)
    (x y : J → ℝ) (a : ℝ) (ap : 0 < a) (a1 : a < 1)
    (xf : Feasible C₂ x) (yf : Feasible C₂ y) (xp : P₂ x) (yp : P₂ y)
    (eq : ∀ j, push embed z j = a * x j + (1-a) * y j) :
    x = push embed z ∧ y = push embed z := by
  classical
  have supp (j : J) (hj : j ∉ Set.range embed) : x j = 0 ∧ y j = 0 := by
    have E := eq j
    rw [push_supported embed z j hj] at E
    have p := mul_nonneg ap.le (xf.1 j)
    have q := mul_nonneg (by linarith : 0 ≤ 1-a) (yf.1 j)
    constructor
    · by_contra h
      have g := mul_pos ap (lt_of_le_of_ne (xf.1 j) (Ne.symm h))
      linarith
    · by_contra h
      have g := mul_pos (by linarith : 0 < 1-a) (lt_of_le_of_ne (yf.1 j) (Ne.symm h))
      linarith
  have xs : Supported embed x := fun j h => (supp j h).1
  have ys : Supported embed y := fun j h => (supp j h).2
  have X := pull_feasible C C₂ D embed left right x xf xs
  have Y := pull_feasible C C₂ D embed left right y yf ys
  have H := hz (fun i => x (embed (.inl i))) (fun i => y (embed (.inl i))) a ap a1 X.1 Y.1 (pullCond x xs xp) (pullCond y ys yp)
    (fun i => by simpa [push_in] using eq (embed (.inl i)))
  constructor <;> funext j <;> by_cases hj : j ∈ Set.range embed
  · obtain ⟨k,rfl⟩ := hj
    cases k with
    | inl i => simpa [push_in] using congrFun H.1 i
    | inr i => simpa [push_in] using X.2 i
  · rw [xs j hj,push_supported embed z j hj]
  · obtain ⟨k,rfl⟩ := hj
    cases k with
    | inl i => simpa [push_in] using congrFun H.2 i
    | inr i => simpa [push_in] using Y.2 i
  · rw [ys j hj,push_supported embed z j hj]

theorem objective (z : I → ℝ) :
    (∑ j, push embed z j) = (∑ i, z i) + 4 := by simpa using sum_push embed z (fun _ => 1)

def denominator {I : Type*} (z : I → ℝ) (n : ℕ) : Prop :=
  ∀ i, ∃ b : ℤ, (n : ℝ) * z i = b

theorem denominator_iff (z : I → ℝ) (n : ℕ) :
    denominator (push embed z) n ↔ denominator z n := by
  constructor
  · intro h i
    simpa [push_in] using h (embed (.inl i))
  · intro h j
    by_cases hj : j ∈ Set.range embed
    · obtain ⟨k,rfl⟩ := hj
      cases k with
      | inl i => simpa [push_in] using h i
      | inr i => exact ⟨n,by simp [push_in]⟩
    · exact ⟨0,by simp [push_supported embed z j hj]⟩

end TIR3.DiamondLPCore

#print axioms TIR3.DiamondLPCore.lift_feasible
#print axioms TIR3.DiamondLPCore.lift_extreme
#print axioms TIR3.DiamondLPCore.denominator_iff
