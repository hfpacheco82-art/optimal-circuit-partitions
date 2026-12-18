import TIR3RegionalExtend

open scoped BigOperators
namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1600000

abbrev CubeBool (n : ℕ) := Fin n → Bool

def hasViolation {n : ℕ} (x : CubeBool n) : Prop := ∃ i, x i = true

def marg {n : ℕ} (p : CubeBool n → ℝ) (i : Fin n) : ℝ := event p fun x => x i = true

theorem union_constraints {n : ℕ} {p : CubeBool n → ℝ} (hp : IsLaw p) :
    0 ≤ event p hasViolation ∧ event p hasViolation ≤ 1 ∧
      (∀ i, marg p i ≤ event p hasViolation) ∧ event p hasViolation ≤ ∑ i, marg p i := by
  refine ⟨(event_bounds hp _).1,(event_bounds hp _).2,?_,?_⟩
  · intro i
    apply Finset.sum_le_sum
    intro x _
    by_cases h : x i = true
    · simp [hasViolation, h, show ∃ j, x j = true from ⟨i,h⟩]
    · simp only [if_neg h]
      split <;> simp [hp.1]
  · unfold marg event
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : hasViolation x
    · obtain ⟨i,hi⟩ := h
      rw [if_pos (show hasViolation x from ⟨i,hi⟩)]
      let g (j : Fin n) := if x j = true then p x else 0
      have hg : g i = p x := by simp [g,hi]
      have hh : g i ≤ ∑ j, g j :=
        Finset.single_le_sum (fun j _ => by by_cases h : x j = true <;> simp [g,h,hp.1]) (Finset.mem_univ i)
      calc
        p x = g i := hg.symm
        _ ≤ ∑ j, g j := hh
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : x j = true <;> simp [g,hj]
    · rw [if_neg h]
      exact Finset.sum_nonneg fun j _ => by split <;> simp [hp.1]

theorem realize_union {n : ℕ} (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i)
    (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hul : ∀ i, q i ≤ u)
    (huu : u ≤ ∑ i, q i) :
    ∃ p : CubeBool n → ℝ, IsLaw p ∧ (∀ i, marg p i = q i) ∧ event p hasViolation = u := by
  induction n generalizing u with
  | zero =>
    have h0 : u = 0 := le_antisymm (by simpa using huu) hu
    subst u
    haveI : Unique (CubeBool 0) := Pi.uniqueOfIsEmpty _
    refine ⟨fun _ => 1,⟨fun _ => zero_le_one,by simp⟩,fun i => Fin.elim0 i,?_⟩
    simp [event,hasViolation]
  | succ n IH =>
    let q' (i : Fin n) := q i.succ
    let u' := min u (∑ i, q' i)
    have hS : 0 ≤ ∑ i, q' i := Finset.sum_nonneg fun i _ => hq i.succ
    have hl' (i) : q' i ≤ u' := le_min (hul i.succ) (Finset.single_le_sum
        (fun j _ => hq j.succ) (Finset.mem_univ i))
    obtain ⟨p,hp,hpMarg,hpU⟩ := IH q' (fun i => hq i.succ) u' (le_min hu hS)
      ((min_le_left _ _).trans hu1) hl' (min_le_right _ _)
    let t := u' + q 0 - u
    have ht : 0 ≤ t := by
      rw [Fin.sum_univ_succ] at huu
      dsimp [t,u',q']
      rcases le_total u (∑ i : Fin n, q i.succ) with H | H
      · rw [min_eq_left H]; linarith [hq 0]
      · rw [min_eq_right H]; linarith
    have htq : 0 ≤ q 0-t := by dsimp [t]; linarith [min_le_left u (∑ i, q' i)]
    obtain ⟨w,hw,hwS,hwQ,hwU⟩ := event_extension hp hasViolation (q 0) t ht
      (by rw [hpU]; dsimp [t]; linarith [hul 0]) htq (by rw [hpU]; dsimp [t]; linarith)
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    let p' := w ∘ e.symm
    refine ⟨p',⟨fun x => hw.1 _,?_⟩,fun i => ?_,?_⟩
    · rw [← e.sum_comp]
      simpa [p'] using hw.2
    · refine Fin.cases ?_ (fun j => ?_) i
      · unfold marg event
        rw [← e.sum_comp]
        exact hwQ
      · unfold marg event
        rw [← e.sum_comp]
        have H' : (∑ x : Bool × CubeBool n, @ite ℝ ((e x) j.succ = true)
            (Classical.propDecidable _) (p' (e x)) 0) =
            ∑ x : Bool × CubeBool n, if x.2 j = true then w x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          have he : (e x) j.succ = x.2 j := rfl
          simp [he,p']
        rw [H']
        rw [Fintype.sum_prod_type_right]
        have h (x : CubeBool n) : (∑ b : Bool, if x j = true then w (b,x) else 0) =
            if x j = true then p x else 0 := by
          rw [Fintype.sum_bool]
          by_cases hj : x j = true
          · simp only [hj,if_true]
            exact hwS x
          · simp [hj]
        rw [show (∑ x, ∑ c : Bool, if x j = true then w (c,x) else 0) =
            (∑ x, if x j = true then p x else 0) from Finset.sum_congr rfl (fun x _ => h x)]
        refine (Eq.trans ?_ (hpMarg j))
        unfold marg event
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x j = true <;> simp [hx]
    · unfold event
      rw [← e.sum_comp]
      have H (x : Bool × CubeBool n) : hasViolation (e x) ↔ x.1 = true ∨ hasViolation x.2 := by
        constructor
        · rintro ⟨i,hi⟩
          refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) i hi
        · rintro (h | ⟨j,h⟩)
          · exact ⟨0,h⟩
          · exact ⟨j.succ,h⟩
      have hc (x : Bool × CubeBool n) : p' (e x) = w x := by simp [p']
      simp only [H,hc]
      have he : (∑ x : Bool × CubeBool n, if x.1 = true ∨ hasViolation x.2 then w x else 0) =
          event w (fun x => x.1 = true ∨ hasViolation x.2) := by
        unfold event
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : x.1 = true ∨ hasViolation x.2 <;> simp [h]
      rw [he,hwU,hpU]
      dsimp [t]
      ring

def noViolation {n : ℕ} (x : CubeBool n) := ¬hasViolation x

theorem exact_regional_range {n : ℕ} (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : ∀ i, q i ≤ 1) (r : ℝ) :
    (∃ p : CubeBool n → ℝ, IsLaw p ∧ (∀ i, marg p i = q i) ∧ event p noViolation = r) ↔
      max 0 (1-∑ i, q i) ≤ r ∧ r ≤ 1 ∧ (∀ i, r ≤ 1-q i) := by
  constructor
  · rintro ⟨p,hp,hpQ,hr⟩
    change event p (fun x => ¬hasViolation x) = r at hr
    rw [event_compl hp] at hr
    obtain ⟨h0,hU,hl,hS⟩ := union_constraints hp
    simp_rw [hpQ] at hS
    refine ⟨max_le ?_ ?_,?_,fun i => ?_⟩
    · linarith
    · linarith
    · linarith
    · have := hl i
      rw [hpQ] at this
      linarith
  · rintro ⟨hr,hr1,hrq⟩
    have hr0 := le_trans (le_max_left (0:ℝ) (1-∑ i, q i)) hr
    have hrS := le_trans (le_max_right (0:ℝ) (1-∑ i, q i)) hr
    obtain ⟨p,hp,hm,he⟩ := realize_union q hq (1-r) (by linarith) (by linarith)
      (fun i => by linarith [hrq i]) (by linarith)
    exact ⟨p,hp,hm,by change event p (fun x => ¬hasViolation x) = r; rw [event_compl hp,he]; ring⟩

#print axioms realize_union
#print axioms exact_regional_range
end
end TIR3.MetricMoments
