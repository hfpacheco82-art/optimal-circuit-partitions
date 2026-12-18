import M05V71Witness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace M06.V75
variable {E V X : Type*} [DecidableEq E]

def chi (inside : X → E → Bool) (x : X) (A : Finset E) : Bool :=
  (A.filter (fun e => inside x e = true)).card % 2 == 1

def ind (b : Bool) : ℝ := if b then 1 else 0

def slack (inside : X → E → Bool) (support : Finset X) (u : X → ℝ)
    (k : ℝ) (A : Finset E) : ℝ :=
  (A.card : ℝ) + (∑ x ∈ support, u x * ind (chi inside x A)) - k

theorem chi_insert (inside : X → E → Bool) (x : X) {e : E} {A : Finset E} (h : e ∉ A) :
    chi inside x (insert e A) = xor (inside x e) (chi inside x A) := by
  unfold chi
  cases hb : inside x e
  · simp [Finset.filter_insert, hb]
  · have hh : e ∉ A.filter (fun a => inside x a = true) := fun he => h (Finset.mem_filter.mp he).1
    simp only [Finset.filter_insert, hb, if_true, Finset.card_insert_of_not_mem hh]
    have m : (Finset.filter (fun a => inside x a = true) A).card % 2 = 0 ∨
      (Finset.filter (fun a => inside x a = true) A).card % 2 = 1 := by omega
    rcases m with m | m
    · have h' : ((Finset.filter (fun a => inside x a = true) A).card + 1) % 2 = 1 := by omega
      simp [m,h']
    · have h' : ((Finset.filter (fun a => inside x a = true) A).card + 1) % 2 = 0 := by omega
      simp [m,h']

def disc (inside : X → E → Bool) (x : X) (e f : E) : Bool :=
  xor (inside x e) (inside x f)

theorem xor_delta (b d : Bool) : ind (xor d b) - ind b = 2 * (1 - ind b) * ind d - ind d := by
  cases b <;> cases d <;> norm_num [ind]

theorem slack_delete_pair (inside : X → E → Bool) (support : Finset X) (u : X → ℝ)
    (k : ℝ) {B : Finset E} {e f : E} (he : e ∉ B) (hf : f ∉ B) (hef : e ≠ f)
    (hm : ∑ x ∈ support, u x * ind (disc inside x e f) = 2) :
    slack inside support u k (insert e (insert f B)) - slack inside support u k B =
      2 * ∑ x ∈ support, u x * ((1 - ind (chi inside x B)) * ind (disc inside x e f)) := by
  have he' : e ∉ insert f B := by simp [hef, he]
  unfold slack
  rw [Finset.card_insert_of_not_mem he', Finset.card_insert_of_not_mem hf]
  have hid : ∀ x, chi inside x (insert e (insert f B)) =
      xor (disc inside x e f) (chi inside x B) := by
    intro x
    rw [chi_insert _ _ he', chi_insert _ _ hf]
    unfold disc
    cases inside x e <;> cases inside x f <;> cases chi inside x B <;> rfl
  push_cast
  have term : ∀ x, u x * ind (chi inside x (insert e (insert f B))) - u x * ind (chi inside x B) =
      2 * (u x * ((1 - ind (chi inside x B)) * ind (disc inside x e f))) - u x * ind (disc inside x e f) := by
    intro x
    rw [hid]
    calc
      _ = u x * (ind (xor (disc inside x e f) (chi inside x B)) - ind (chi inside x B)) := by ring
      _ = _ := by rw [xor_delta]; ring
  have hh := Finset.sum_congr (show support = support from rfl) (fun x _ => term x)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hh
  linarith

theorem slack_delete_pair_equality (inside : X → E → Bool) (support : Finset X) (u : X → ℝ)
    (k : ℝ) {B : Finset E} {e f : E} (he : e ∉ B) (hf : f ∉ B) (hef : e ≠ f)
    (hm : ∑ x ∈ support, u x * ind (disc inside x e f) = 2)
    (hu : ∀ x ∈ support, 0 ≤ u x) :
    slack inside support u k (insert e (insert f B)) = slack inside support u k B ↔
      ∀ x ∈ support, 0 < u x → disc inside x e f = true → chi inside x B = true := by
  let g : X → ℝ := fun x => u x * ((1 - ind (chi inside x B)) * ind (disc inside x e f))
  have hg (x) (hx : x ∈ support) : 0 ≤ g x := by
    cases hb : chi inside x B <;> cases hd : disc inside x e f <;> simp [g,ind,hb,hd,hu x hx]
  have hid := slack_delete_pair inside support u k he hf hef hm
  change _ - _ = 2 * ∑ x ∈ support, g x at hid
  constructor
  · intro hs x hx hp hd
    by_contra hb
    have hz : chi inside x B = false := Bool.eq_false_iff.mpr hb
    have hpos : 0 < g x := by simpa [g,ind,hz,hd]
    have hle : g x ≤ ∑ y ∈ support, g y := Finset.single_le_sum (f := g) hg hx
    linarith
  · intro h
    have hz : ∑ x ∈ support, g x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hp : 0 < u x
      · cases hd : disc inside x e f
        · simp [g,ind,hd]
        · simp [g,ind,hd,h x hx hp hd]
      · have heq : u x = 0 := le_antisymm (le_of_not_gt hp) (hu x hx)
        simp [g,heq]
    linarith

theorem weighted_disc_from_exits (v a b : X → Bool) (support : Finset X) (u : X → ℝ)
    (noTwo : ∀ x ∈ support, v x = true → a x = true ∨ b x = true)
    (ha : ∑ x ∈ support, u x * ind (v x && !(a x)) = 1)
    (hb : ∑ x ∈ support, u x * ind (v x && !(b x)) = 1) :
    ∑ x ∈ support, u x * ind (xor (v x && a x) (v x && b x)) = 2 := by
  have idn : ∀ x ∈ support,
      u x * ind (xor (v x && a x) (v x && b x)) =
      u x * ind (v x && !(a x)) + u x * ind (v x && !(b x)) := by
    intro x hx
    cases hv : v x <;> cases haa : a x <;> cases hbb : b x <;> simp [hv,haa,hbb,ind]
    exact (noTwo x hx hv).elim (fun h => by simp [haa] at h) (fun h => by simp [hbb] at h)
  rw [Finset.sum_congr rfl idn, Finset.sum_add_distrib, ha,hb]
  norm_num

def EdgeMatching (touch : E → E → Prop) (A : Finset E) : Prop :=
  ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ touch e f

theorem odd_matching_iff (inside : X → E → Bool) (support : Finset X) (u : X → ℝ)
    (k : ℝ) (touch : E → E → Prop) (hu : ∀ x ∈ support, 0 ≤ u x)
    (mass : ∀ e f, e ≠ f → touch e f →
      ∑ x ∈ support, u x * ind (disc inside x e f) = 2) :
    (∀ A : Finset E, A.card % 2 = 1 → 0 ≤ slack inside support u k A) ↔
    (∀ A : Finset E, A.card % 2 = 1 → EdgeMatching touch A → 0 ≤ slack inside support u k A) := by
  classical
  constructor
  · exact fun h A hA _ => h A hA
  · intro h A
    induction A using Finset.strongInduction with
    | H A IH =>
      intro hodd
      by_cases hmatch : EdgeMatching touch A
      · exact h A hodd hmatch
      · simp only [EdgeMatching, not_forall, not_not] at hmatch
        obtain ⟨e,he,f,hf,hef,ht⟩ := hmatch
        let B := (A.erase e).erase f
        have hnE : e ∉ B := fun hB => Finset.not_mem_erase e A (Finset.mem_of_mem_erase hB)
        have hnF : f ∉ B := Finset.not_mem_erase f _
        have hf' : f ∈ A.erase e := Finset.mem_erase.mpr ⟨Ne.symm hef,hf⟩
        have hB : B ⊂ A := Finset.ssubset_of_ssubset_of_subset (Finset.erase_ssubset hf') (Finset.erase_subset _ _)
        have hAE : insert e (insert f B) = A := by simp [B, Finset.insert_erase hf', Finset.insert_erase he]
        have hoddB : B.card % 2 = 1 := by
          have hc := congrArg Finset.card hAE
          rw [Finset.card_insert_of_not_mem (by simp [hef, hnE]), Finset.card_insert_of_not_mem hnF] at hc
          omega
        have hlow := IH B hB hoddB
        have hid := slack_delete_pair inside support u k hnE hnF hef (mass e f hef ht)
        rw [hAE] at hid
        have hnon : 0 ≤ ∑ x ∈ support, u x * ((1 - ind (chi inside x B)) * ind (disc inside x e f)) := by
          apply Finset.sum_nonneg
          intro x hx
          cases h1 : chi inside x B <;> cases h2 : disc inside x e f <;> simp [ind,h1,h2,hu x hx]
        linarith

#print axioms chi_insert
#print axioms xor_delta
#print axioms slack_delete_pair
#print axioms slack_delete_pair_equality
#print axioms weighted_disc_from_exits
#print axioms odd_matching_iff
end M06.V75
