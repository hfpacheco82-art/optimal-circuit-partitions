import TIR3AdaptiveTranscript
import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators
namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1600000
variable {X : Type*} [Fintype X]

def event (p : X → ℝ) (S : X → Prop) : ℝ := ∑ x, if S x then p x else 0

theorem event_bounds {p : X → ℝ} (hp : IsLaw p) (S : X → Prop) :
    0 ≤ event p S ∧ event p S ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun x _ => by by_cases h : S x <;> simp [h,hp.1],?_⟩
  rw [← hp.2]
  exact Finset.sum_le_sum fun x _ => by by_cases h : S x <;> simp [h,hp.1]

theorem event_compl {p : X → ℝ} (hp : IsLaw p) (S : X → Prop) :
    event p (fun x => ¬S x) = 1 - event p S := by
  apply (eq_sub_iff_add_eq.mpr ?_)
  rw [event,event,← Finset.sum_add_distrib,← hp.2]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : S x <;> simp [h]

theorem event_scale (p : X → ℝ) (S : X → Prop) (c : ℝ) :
    (∑ x, if S x then c * p x else 0) = c * event p S := by
  rw [event, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : S x <;> simp [h]

theorem unit_ratio {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ a/b ∧ a/b ≤ 1 ∧ (a/b)*b = a := by
  by_cases hb : b = 0
  · have h : a = 0 := le_antisymm (hb ▸ hab) ha
    simp [h,hb]
  · have hb' := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
    exact ⟨div_nonneg ha hb'.le,(div_le_iff₀ hb').2 (by simpa using hab),div_mul_cancel₀ a hb⟩

theorem event_extension {p : X → ℝ} (hp : IsLaw p) (S : X → Prop) (q t : ℝ)
    (ht : 0 ≤ t) (htS : t ≤ event p S) (htq : 0 ≤ q-t)
    (htqS : q-t ≤ 1-event p S) :
    ∃ w : Bool × X → ℝ, IsLaw w ∧
      (∀ x, w (true,x) + w (false,x) = p x) ∧
      event w (fun x => x.1 = true) = q ∧
      event w (fun x => x.1 = true ∨ S x.2) = event p S + q - t := by
  let u := event p S
  let a := t/u
  let b := (q-t)/(1-u)
  let r (x : X) := if S x then a else b
  let w (x : Bool × X) := if x.1 then r x.2 * p x.2 else (1-r x.2) * p x.2
  obtain ⟨ha1,ha2,ha3⟩ := unit_ratio ht htS
  obtain ⟨hb1,hb2,hb3⟩ := unit_ratio htq htqS
  have ha : a*u = t := ha3
  have hb : b*(1-u) = q-t := hb3
  have hr (x) : 0 ≤ r x ∧ r x ≤ 1 := by
    by_cases h : S x
    · simpa [r,h,a,u] using And.intro ha1 ha2
    · simpa [r,h,b,u] using And.intro hb1 hb2
  have hsum (x) : w (true,x) + w (false,x) = p x := by simp [w]; ring
  have hsum' : ∑ x, w (true,x) = q := by
    change (∑ x, r x * p x) = q
    have h (x) : r x * p x = (if S x then a*p x else 0) +
        (if ¬S x then b*p x else 0) := by by_cases H : S x <;> simp [r,H]
    simp_rw [h]
    rw [Finset.sum_add_distrib,event_scale]
    have he : (∑ x, if ¬S x then b * p x else 0) = b * (1-u) := by
      calc
        _ = b * event p (fun x => ¬S x) := by
          rw [event,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : S x <;> simp [h]
        _ = _ := by exact congrArg (fun x => b*x) (event_compl hp S)
    rw [he]
    change a*u+b*(1-u) = q
    rw [ha,hb]
    ring
  refine ⟨w,⟨?_,?_⟩,hsum,?_,?_⟩
  · rintro ⟨c,x⟩
    cases c
    · exact mul_nonneg (sub_nonneg.2 (hr x).2) (hp.1 x)
    · exact mul_nonneg (hr x).1 (hp.1 x)
  · rw [Fintype.sum_prod_type_right]
    have H (x) : (∑ c : Bool, w (c,x)) = p x := by
      rw [Fintype.sum_bool]
      exact hsum x
    simpa only [H] using hp.2
  · unfold event
    rw [Fintype.sum_prod_type]
    simpa only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true,Finset.sum_const_zero,zero_add,add_zero] using hsum'
  · unfold event
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true,false_or,true_or,if_true]
    rw [hsum']
    have F (x) : (if S x then w (false,x) else 0) = if S x then (1-a)*p x else 0 := by
      by_cases H : S x <;> simp [w,r,H]
    simp_rw [F,event_scale]
    change q+(1-a)*u = u+q-t
    nlinarith [ha]

#print axioms event_extension
end
end TIR3.MetricMoments
