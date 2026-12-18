import TIR3RegionalRange

open scoped BigOperators
namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1600000
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem event_equiv (e : X ≃ Y) (p : X → ℝ) (S : Y → Prop) :
    event (p ∘ e.symm) S = event p (fun x => S (e x)) := by
  unfold event
  rw [← e.sum_comp]
  simp [Function.comp_apply]

theorem law_equiv (e : X ≃ Y) (p : X → ℝ) (h : IsLaw p) : IsLaw (p ∘ e.symm) := by
  refine ⟨fun _ => h.1 _,?_⟩
  rw [← e.sum_comp]
  simpa [Function.comp_apply] using h.2

def joint (p : X → ℝ) (q : Y → ℝ) (z : X × Y) := p z.1 * q z.2

theorem law_joint {p : X → ℝ} {q : Y → ℝ} (hp : IsLaw p) (hq : IsLaw q) : IsLaw (joint p q) := by
  refine ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp [joint,← Finset.mul_sum,hp.2,hq.2]

theorem event_joint_left (p : X → ℝ) {q : Y → ℝ} (hq : IsLaw q) (S : X → Prop) :
    event (joint p q) (fun z => S z.1) = event p S := by
  unfold event
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : S x
  · simp [h,joint,← Finset.mul_sum,hq.2]
  · simp [h]

theorem event_joint_right {p : X → ℝ} (q : Y → ℝ) (hp : IsLaw p) (S : Y → Prop) :
    event (joint p q) (fun z => S z.2) = event q S := by
  unfold event
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : S y
  · simp [h,joint,← Finset.sum_mul,hp.2]
  · simp [h]

def projectLaw (p : X × Y → ℝ) (x : X) := ∑ y, p (x,y)

theorem law_project {p : X × Y → ℝ} (hp : IsLaw p) : IsLaw (projectLaw p) :=
  ⟨fun x => Finset.sum_nonneg (fun y _ => hp.1 (x,y)), by simpa [projectLaw,Fintype.sum_prod_type] using hp.2⟩

theorem event_project (p : X × Y → ℝ) (S : X → Prop) :
    event (projectLaw p) S = event p (fun z => S z.1) := by
  unfold event
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : S x <;> simp [h,projectLaw]

variable {I : Type*} [Fintype I] [DecidableEq I]

def boolMarg (p : (I → Bool) → ℝ) (i : I) := event p fun x => x i = true

def clear (x : I → Bool) : Prop := ∀ i, x i = false

def reindexBool (e : X ≃ Y) : (X → Bool) ≃ (Y → Bool) where
  toFun f := f ∘ e.symm
  invFun f := f ∘ e
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp

theorem regional_range_general (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (r : ℝ) :
    (∃ p : (I → Bool) → ℝ, IsLaw p ∧ (∀ i, boolMarg p i = q i) ∧ event p clear = r) ↔
      max 0 (1-∑ i, q i) ≤ r ∧ r ≤ 1 ∧ (∀ i, r ≤ 1-q i) := by
  let e := Fintype.equivFin I
  let F := reindexBool e
  have hh {n : ℕ} (x : Fin n → Bool) : noViolation x ↔ clear x := by
    constructor
    · intro h i
      have hn : x i ≠ true := fun hi => h ⟨i,hi⟩
      cases h' : x i <;> simp_all
    · rintro h ⟨i,hi⟩
      simp [h i] at hi
  have E : (∃ p : (I → Bool) → ℝ, IsLaw p ∧ (∀ i, boolMarg p i = q i) ∧ event p clear = r) ↔
       ∃ p : CubeBool (Fintype.card I) → ℝ, IsLaw p ∧
        (∀ i, marg p i = q (e.symm i)) ∧ event p noViolation = r := by
    constructor
    · rintro ⟨p,hp,hM,hc⟩
      refine ⟨p ∘ F.symm,law_equiv F p hp, ?_,?_⟩
      · intro i
        simpa [marg,boolMarg,reindexBool,F] using
          (event_equiv F p (fun x => x i = true)).trans (hM (e.symm i))
      · rw [event_equiv]
        have he : (fun x => noViolation (F x)) = (clear : (I → Bool) → Prop) := by
          funext x
          apply propext
          rw [hh]
          exact (e.symm.surjective.forall (p := fun i => x i = false)).symm
        rw [he,hc]
    · rintro ⟨p,hp,hM,hc⟩
      refine ⟨p ∘ F,law_equiv F.symm p hp, ?_,?_⟩
      · intro i
        simpa [marg,boolMarg,reindexBool,F] using
          (event_equiv F.symm p (fun x => x i = true)).trans (hM (e i))
      · rw [show event (p ∘ F) clear = event p (fun x => clear (F.symm x)) from event_equiv F.symm p _]
        have he : (fun x => clear (F.symm x)) = (noViolation : CubeBool (Fintype.card I) → Prop) := by
          funext x
          apply propext
          rw [hh]
          exact (e.surjective.forall (p := fun i => x i = false)).symm
        rw [he,hc]
  rw [E,exact_regional_range _ (fun i => hq _) (fun i => h1 _)]
  rw [e.symm.sum_comp, e.symm.surjective.forall]

theorem arbitrary_marginals (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) :
    ∃ p : (I → Bool) → ℝ, IsLaw p ∧ ∀ i, boolMarg p i = q i := by
  obtain ⟨p,hp,hm,_⟩ := (regional_range_general q hq h1 (max 0 (1-∑ i,q i))).2
    ⟨le_rfl,max_le (by norm_num) (by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hq i]),
      fun i => max_le (by linarith [h1 i]) (by linarith [Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ i)])⟩
  exact ⟨p,hp,hm⟩

#print axioms regional_range_general
#print axioms arbitrary_marginals
end
end TIR3.MetricMoments
