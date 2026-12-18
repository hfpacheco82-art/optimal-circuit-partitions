import CP07V96Incidence

open scoped BigOperators
open Finset

namespace TIR2.CP07.V96
noncomputable section
open Classical

/-- A component is free if it contains a distinguished passage;
otherwise its closed pieces must have an even total parity. -/
def LocalEffect (a b : ℕ) (free : Bool) (z : ℤ) : Prop :=
  ∃ i j : ℕ, i ≤ a ∧ j ≤ b ∧ (free = true ∨ (i + j) % 2 = 0) ∧ z = (i : ℤ) - j

def I (a b : ℕ) (z : ℤ) : Prop := -(b : ℤ) ≤ z ∧ z ≤ (a : ℤ)

def EvenI (a b : ℕ) (z : ℤ) : Prop := I a b z ∧ z % 2 = 0

def evenDown (n : ℕ) := 2 * (n / 2)

theorem localEffect_free (a b : ℕ) (z : ℤ) :
    LocalEffect a b true z ↔ I a b z := by
  constructor
  · rintro ⟨i,j,hi,hj,_,rfl⟩
    unfold I
    omega
  · intro h
    rcases h with ⟨hlo,hhi⟩
    by_cases hz : 0 ≤ z
    · exact ⟨z.toNat, 0, by omega, by omega, Or.inl rfl, by omega⟩
    · exact ⟨0, (-z).toNat, by omega, by omega, Or.inl rfl, by omega⟩

theorem localEffect_even (a b : ℕ) (z : ℤ) :
    LocalEffect a b false z ↔ EvenI (evenDown a) (evenDown b) z := by
  unfold LocalEffect EvenI I evenDown
  constructor
  · rintro ⟨i,j,hi,hj,hh,hz⟩
    rcases hh with hh | hh
    · contradiction
    · omega
  · rintro ⟨⟨hlo,hhi⟩,he⟩
    by_cases hz : 0 ≤ z
    · exact ⟨z.toNat, 0, by omega, by omega, Or.inr (by omega), by omega⟩
    · exact ⟨0, (-z).toNat, by omega, by omega, Or.inr (by omega), by omega⟩

/-- A single component, phrased on finite sets of left, right and
distinguished vertices. The sets are disjoint by the original partition. -/
def EffectFrom {A : Type*} (s t u : Finset A) (z : ℤ) : Prop :=
  ∃ s' ⊆ s, ∃ t' ⊆ t, ∃ u' ⊆ u,
    (s'.card + t'.card + u'.card) % 2 = 0 ∧ z = (s'.card : ℤ) - t'.card

theorem effectFrom_iff_local {A : Type*} (s t u : Finset A) (z : ℤ) :
    EffectFrom s t u z ↔ LocalEffect s.card t.card (decide u.Nonempty) z := by
  unfold EffectFrom LocalEffect
  constructor
  · rintro ⟨s',hs,t',ht,u',hu,hp,hz⟩
    refine ⟨s'.card,t'.card,card_le_card hs,card_le_card ht,?_,hz⟩
    by_cases h : u.Nonempty
    · exact Or.inl (decide_eq_true h)
    · have h' : u'.card = 0 := by
        have hu' := card_le_card hu
        have e : u = ∅ := not_nonempty_iff_eq_empty.mp h
        rw [e, card_empty] at hu'
        omega
      exact Or.inr (by simpa [h'] using hp)
  · rintro ⟨i,j,hi,hj,hp,hz⟩
    obtain ⟨s',hs,es⟩ := exists_subset_card_eq hi
    obtain ⟨t',ht,et⟩ := exists_subset_card_eq hj
    by_cases h : (i + j) % 2 = 0
    · exact ⟨s',hs,t',ht,∅,empty_subset _,by simpa [es,et] using h, by simpa [es,et] using hz⟩
    · have ne := of_decide_eq_true (hp.resolve_right h)
      obtain ⟨v,hv⟩ := ne
      refine ⟨s',hs,t',ht,{v},singleton_subset_iff.mpr hv,?_,?_⟩
      · rw [es,et,card_singleton]; omega
      · simpa [es,et] using hz

def Mink (P Q : ℤ → Prop) (z : ℤ) : Prop :=
  ∃ x y, P x ∧ Q y ∧ z = x + y

theorem mink_I_I (a b c d : ℕ) (z : ℤ) :
    Mink (I a b) (I c d) z ↔ I (a+c) (b+d) z := by
  unfold Mink I
  constructor
  · rintro ⟨x,y,⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩,rfl⟩
    omega
  · rintro ⟨hz₁,hz₂⟩
    let x := max (-(b : ℤ)) (z-c)
    exact ⟨x,z-x,⟨by dsimp [x]; omega,by dsimp [x]; omega⟩,
      ⟨by dsimp [x]; omega,by dsimp [x]; omega⟩,by omega⟩

theorem mink_EvenI_EvenI (a b c d : ℕ)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0) (z : ℤ) :
    Mink (EvenI a b) (EvenI c d) z ↔ EvenI (a+c) (b+d) z := by
  unfold Mink EvenI I
  constructor
  · rintro ⟨x,y,⟨⟨hx₁,hx₂⟩,hx₀⟩,⟨⟨hy₁,hy₂⟩,hy₀⟩,rfl⟩
    omega
  · rintro ⟨⟨hz₁,hz₂⟩,hz₀⟩
    let x := max (-(b : ℤ)) (z-c)
    refine ⟨x,z-x,⟨⟨by dsimp [x]; omega,by dsimp [x]; omega⟩,?_⟩,
      ⟨⟨by dsimp [x]; omega,by dsimp [x]; omega⟩,?_⟩,by omega⟩
    · dsimp [x]; omega
    · dsimp [x]; omega

/-- A nontrivial integer interval fills all parity holes in its
Minkowski sum with an even interval. -/
theorem mink_I_EvenI (a b c d : ℕ)
    (hn : 0 < a + b) (hc : c % 2 = 0) (hd : d % 2 = 0) (z : ℤ) :
    Mink (I a b) (EvenI c d) z ↔ I (a+c) (b+d) z := by
  unfold Mink EvenI I
  constructor
  · rintro ⟨x,y,⟨hx₁,hx₂⟩,⟨⟨hy₁,hy₂⟩,_⟩,rfl⟩
    omega
  · rintro ⟨hz₁,hz₂⟩
    let m := max (-(d : ℤ)) (z-a)
    let y := m + m%2
    have h₀ : m ≤ y := by dsimp [y]; omega
    have h₁ : y ≤ (c : ℤ) := by dsimp [y,m]; omega
    have h₂ : y ≤ z+(b : ℤ) := by dsimp [y,m]; omega
    refine ⟨z-y,y,⟨by omega,?_⟩,⟨⟨?_,h₁⟩,?_⟩,by omega⟩
    · dsimp [m] at h₀; omega
    · dsimp [m] at h₀; omega
    · dsimp [y]; omega

end
end TIR2.CP07.V96
