import CP07V96Spectrum

open scoped BigOperators
open Finset

namespace TIR2.CP07.V96
noncomputable section
open Classical

structure ComponentCounts where
  left : ℕ
  right : ℕ
  free : Bool
  deriving DecidableEq

namespace ComponentCounts

def A (c : ComponentCounts) : ℕ := if c.free then c.left else evenDown c.left

def B (c : ComponentCounts) : ℕ := if c.free then c.right else evenDown c.right

def active (c : ComponentCounts) : Bool := c.free && decide (0 < c.left+c.right)

theorem inactive_even (c : ComponentCounts) (h : c.active = false) :
    c.A % 2 = 0 ∧ c.B % 2 = 0 ∧
    ∀ z, LocalEffect c.left c.right c.free z ↔ EvenI c.A c.B z := by
  cases c with
  | mk a b free =>
    cases free
    · refine ⟨?_,?_,fun z => localEffect_even a b z⟩ <;> simp [A,B,evenDown]
    · have hzero : a+b = 0 := by
        simpa [active,Nat.pos_iff_ne_zero] using h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a b
      refine ⟨rfl,rfl,fun z => ?_⟩
      rw [localEffect_free]
      simp only [A,B,if_true]
      constructor
      · intro h
        have : z = 0 := by rcases h with ⟨h₁,h₂⟩; omega
        exact ⟨h,by omega⟩
      · exact And.left

theorem active_full (c : ComponentCounts) (h : c.active = true) :
    0 < c.A + c.B ∧
    ∀ z, LocalEffect c.left c.right c.free z ↔ I c.A c.B z := by
  have hh : c.free = true ∧ 0 < c.left + c.right := by
    simpa [active] using h
  exact ⟨by simpa [A,B,hh.1] using hh.2,
    fun z => by simpa [A,B,hh.1] using localEffect_free c.left c.right z⟩

end ComponentCounts

def totalA (cs : List ComponentCounts) := (cs.map ComponentCounts.A).sum

def totalB (cs : List ComponentCounts) := (cs.map ComponentCounts.B).sum

def hasActivity (cs : List ComponentCounts) := cs.any ComponentCounts.active

def sumEffects : List ComponentCounts → ℤ → Prop
  | [], z => z = 0
  | c::cs, z => Mink (LocalEffect c.left c.right c.free) (sumEffects cs) z

theorem totals_inactive_even (cs : List ComponentCounts) (h : hasActivity cs = false) :
    totalA cs % 2 = 0 ∧ totalB cs % 2 = 0 := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    have hh : c.active = false ∧ hasActivity cs = false := by simpa [hasActivity] using h
    obtain ⟨h₁,h₂,_⟩ := c.inactive_even hh.1
    obtain ⟨h₃,h₄⟩ := ih hh.2
    change (c.A+totalA cs) % 2 = 0 ∧ (c.B+totalB cs) % 2 = 0
    omega

theorem totals_active_pos (cs : List ComponentCounts) (h : hasActivity cs = true) :
    0 < totalA cs + totalB cs := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    have hh : c.active = true ∨ hasActivity cs = true := by simpa [hasActivity] using h
    change 0 < (c.A+totalA cs)+(c.B+totalB cs)
    rcases hh with hh | hh
    · have := (c.active_full hh).1
      omega
    · have := ih hh
      omega

theorem sumEffects_closed (cs : List ComponentCounts) (z : ℤ) :
    sumEffects cs z ↔ if hasActivity cs then I (totalA cs) (totalB cs) z
      else EvenI (totalA cs) (totalB cs) z := by
  induction cs generalizing z with
  | nil =>
    change z = 0 ↔ EvenI 0 0 z
    unfold EvenI I
    omega
  | cons c cs ih =>
    change Mink (LocalEffect c.left c.right c.free) (sumEffects cs) z ↔
      if c.active || hasActivity cs then I (c.A+totalA cs) (c.B+totalB cs) z
      else EvenI (c.A+totalA cs) (c.B+totalB cs) z
    by_cases hc : c.active = true
    · have h₁ := c.active_full hc
      simp only [hc, true_or, Bool.true_eq, if_true]
      by_cases hs : hasActivity cs = true
      · simp_rw [funext fun q => propext (h₁.2 q), funext fun q => propext (ih q),hs,if_true]
        exact mink_I_I _ _ _ _ _
      · have hs' : hasActivity cs = false := by simpa using hs
        obtain ⟨hs₁,hs₂⟩ := totals_inactive_even cs hs'
        simp_rw [funext fun q => propext (h₁.2 q), funext fun q => propext (ih q),hs',Bool.false_eq_true, if_false]
        exact mink_I_EvenI _ _ _ _ h₁.1 hs₁ hs₂ _
    · have hc' : c.active = false := by simpa using hc
      obtain ⟨hc₁,hc₂,hc₃⟩ := c.inactive_even hc'
      simp only [hc', false_or]
      by_cases hs : hasActivity cs = true
      · simp_rw [funext fun q => propext (hc₃ q), funext fun q => propext (ih q),hs,if_true]
        have e : Mink (EvenI c.A c.B) (I (totalA cs) (totalB cs)) z ↔
            Mink (I (totalA cs) (totalB cs)) (EvenI c.A c.B) z := by
          unfold Mink
          constructor <;> rintro ⟨x,y,hx,hy,rfl⟩ <;> exact ⟨y,x,hy,hx,by omega⟩
        rw [e, mink_I_EvenI _ _ _ _ (totals_active_pos cs hs) hc₁ hc₂, add_comm c.A, add_comm c.B]
        rfl
      · have hs' : hasActivity cs = false := by simpa using hs
        obtain ⟨hs₁,hs₂⟩ := totals_inactive_even cs hs'
        simp_rw [funext fun q => propext (hc₃ q), funext fun q => propext (ih q),hs',Bool.false_eq_true, if_false]
        exact mink_EvenI_EvenI _ _ _ _ hc₁ hc₂ hs₁ hs₂ _

end
end TIR2.CP07.V96
