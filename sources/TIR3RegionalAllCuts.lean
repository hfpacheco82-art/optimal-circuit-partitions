import TIR3RegionalProjection

open scoped BigOperators
namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1700000
variable {I : Type*} [Fintype I] [DecidableEq I]

def maskOk (S : I → Prop) (b x : I → Bool) : Prop := ∀ i, S i → x i = b i

def flipMask (b : I → Bool) : (I → Bool) ≃ (I → Bool) where
  toFun x i := if b i = true then !x i else x i
  invFun x i := if b i = true then !x i else x i
  left_inv x := by funext i; cases hb : b i <;> simp [hb]
  right_inv x := by funext i; cases hb : b i <;> simp [hb]

theorem flip_marg (b : I → Bool) {p : (I → Bool) → ℝ} (hp : IsLaw p) (i : I) :
    boolMarg (p ∘ (flipMask b).symm) i =
      if b i then 1 - boolMarg p i else boolMarg p i := by
  unfold boolMarg
  rw [event_equiv]
  cases hb : b i
  · have h : (fun x : I → Bool => flipMask b x i = true) = fun x => x i = true := by
      funext x; simp [flipMask,hb]
    simp [h,hb]
  · have h : (fun x : I → Bool => flipMask b x i = true) = fun x => ¬x i = true := by
      funext x; cases hx : x i <;> simp [flipMask,hb,hx]
    rw [h,event_compl hp]
    simp [hb]

theorem flip_event (S : I → Prop) (b : I → Bool) (p : (I → Bool) → ℝ) :
    event (p ∘ (flipMask b).symm) (maskOk S (fun _ => false)) = event p (maskOk S b) := by
  rw [event_equiv]
  congr 1
  funext x
  apply propext
  unfold maskOk
  apply forall_congr'
  intro i
  cases hb : b i <;> cases hx : x i <;> simp [flipMask,hb,hx]

theorem masked_false_range (S : I → Prop) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : ∀ i, q i ≤ 1) (r : ℝ) :
    (∃ p : (I → Bool) → ℝ, IsLaw p ∧ (∀ i, boolMarg p i = q i) ∧
        event p (maskOk S (fun _ => false)) = r) ↔
      max 0 (1-∑ i : {i // S i}, q i.val) ≤ r ∧ r ≤ 1 ∧ (∀ i, S i → r ≤ 1-q i) := by
  let e := Equiv.piEquivPiSubtypeProd S (fun _ => Bool)
  let qs (i : {i // S i}) := q i.val
  let qt (i : {i // ¬ S i}) := q i.val
  have hr (x : I → Bool) : clear (e x).1 ↔ maskOk S (fun _ => false) x := by
    exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.property⟩
  constructor
  · rintro ⟨p,hp,hm,hR⟩
    let w := p ∘ e.symm
    let ps := projectLaw w
    have hps : IsLaw ps := law_project (law_equiv e p hp)
    have hm' (i : {i // S i}) : boolMarg ps i = qs i := by
      unfold boolMarg ps
      simpa [w,e,qs,boolMarg] using
        (event_project w (fun x => x i = true)).trans
          ((event_equiv e p (fun z => z.1 i = true)).trans (hm i.val))
    have hR' : event ps clear = r := by
      rw [show event ps clear = event w (fun z => clear z.1) from event_project w clear,
        show event w (fun z => clear z.1) = _ from event_equiv e p _]
      have H : (fun x => clear (e x).1) = maskOk S (fun _ => false) := funext fun x => propext (hr x)
      rwa [H]
    obtain ⟨hlo,hhi,ha⟩ := (regional_range_general qs (fun i => hq i.val) (fun i => h1 i.val) r).1
      ⟨ps,hps,hm',hR'⟩
    exact ⟨hlo,hhi,fun i hi => ha ⟨i,hi⟩⟩
  · rintro ⟨hlo,hhi,ha⟩
    obtain ⟨ps,hps,hs,hR⟩ := (regional_range_general qs (fun i => hq i.val) (fun i => h1 i.val) r).2
      ⟨hlo,hhi,fun i => ha i i.property⟩
    obtain ⟨pt,hpt,ht⟩ := arbitrary_marginals qt (fun i => hq i.val) (fun i => h1 i.val)
    let w := joint ps pt
    let p := w ∘ e
    refine ⟨p,law_equiv e.symm w (law_joint hps hpt),fun i => ?_,?_⟩
    · unfold boolMarg p
      rw [show event (w ∘ e) (fun x => x i = true) =
          event w (fun z => e.symm z i = true) from event_equiv e.symm w _]
      by_cases hi : S i
      · have H : (fun z => e.symm z i = true) = fun z => z.1 ⟨i,hi⟩ = true := by
          funext z; simp [e,hi]
        rw [H]
        exact (event_joint_left ps hpt _).trans (hs ⟨i,hi⟩)
      · have H : (fun z => e.symm z i = true) = fun z => z.2 ⟨i,hi⟩ = true := by
          funext z; simp [e,hi]
        rw [H]
        exact (event_joint_right pt hps _).trans (ht ⟨i,hi⟩)
    · rw [show event p (maskOk S (fun _ => false)) =
        event w (fun z => maskOk S (fun _ => false) (e.symm z)) from event_equiv e.symm w _]
      have H : (fun z => maskOk S (fun _ => false) (e.symm z)) = fun z => clear z.1 := by
        funext z
        exact propext (by simpa using (hr (e.symm z)).symm)
      rw [H]
      exact (event_joint_left ps hpt _).trans hR

def violationMarg (b : I → Bool) (p : I → ℝ) (i : I) := if b i then 1-p i else p i

theorem complete_cut_range (S : I → Prop) (b : I → Bool) (q : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (r : ℝ) :
    (∃ p : (I → Bool) → ℝ, IsLaw p ∧ (∀ i, boolMarg p i = q i) ∧ event p (maskOk S b) = r) ↔
      max 0 (1-∑ i : {i // S i}, violationMarg b q i.val) ≤ r ∧ r ≤ 1 ∧
      (∀ i, S i → r ≤ 1-violationMarg b q i) := by
  let v := violationMarg b q
  have hl (i) : 0 ≤ v i := by unfold v violationMarg; split <;> linarith [hq i,h1 i]
  have hu (i) : v i ≤ 1 := by unfold v violationMarg; split <;> linarith [hq i,h1 i]
  rw [← masked_false_range S v hl hu r]
  constructor
  · rintro ⟨p,hp,hm,he⟩
    refine ⟨p ∘ (flipMask b).symm,law_equiv (flipMask b) p hp,fun i => ?_,?_⟩
    · simp [flip_marg b hp,hm,v,violationMarg]
    · rwa [flip_event]
  · rintro ⟨p,hp,hm,he⟩
    let p' := p ∘ (flipMask b).symm
    refine ⟨p',law_equiv (flipMask b) p hp,fun i => ?_,?_⟩
    · rw [show boolMarg p' i = _ from flip_marg b hp i,hm]
      cases hb : b i <;> simp [v,violationMarg,hb]
    · have h := flip_event S b p'
      have H : p' ∘ (flipMask b).symm = p := by
        funext x
        have he : (flipMask b).symm = flipMask b := rfl
        change p ((flipMask b).symm ((flipMask b).symm x)) = p x
        nth_rewrite 2 [he]
        rw [Equiv.symm_apply_apply]
      exact h.symm.trans (H ▸ he)

#print axioms masked_false_range
#print axioms complete_cut_range
end
end TIR3.MetricMoments
