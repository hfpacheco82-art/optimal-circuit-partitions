import TIR3NetworkLocalChart

open scoped BigOperators
open TIR2.V87 TIR3.LocalMassBridge TIR3.LocalSupport

namespace TIR3.LocalRegionWeights
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

def unit (k : Fin 16) : Prop := k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8

instance (k : Fin 16) : Decidable (unit k) := by unfold unit; infer_instance

def side (j : Fin 3) (k : Fin 16) : ℕ := if unit k ∧ flag k j = 1 then 1 else 0
def boundary (j l : Fin 3) (k : Fin 16) : ℕ :=
  if unit k ∧ flag k j = 1 ∧ flag k l = 0 then 1 else 0

def double (k : Fin 16) : ℕ := atom k 9 + atom k 10 + atom k 12

variable {I : Type*} [Fintype I]

noncomputable def weight (m : I → Fin 16) (z : I → ℝ) (P : Fin 16 → ℕ) : ℝ :=
  ∑ i, z i * (P (m i) : ℝ)

theorem weight_congr (m : I → Fin 16) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    {P Q : Fin 16 → ℕ} (h : ∀ i, 0 < z i → P (m i) = Q (m i)) :
    weight m z P = weight m z Q := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (hz i).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  · rw [h i e]

theorem weight_add (m : I → Fin 16) (z : I → ℝ) (P Q : Fin 16 → ℕ) :
    weight m z (fun k => P k + Q k) = weight m z P + weight m z Q := by
  simp only [weight,Nat.cast_add,mul_add,Finset.sum_add_distrib]

private theorem full_points : ∀ k : Fin 16, k = 0 ∨ k = 7 ∨ k = 8 →
    (∀ j, side j k = atom k 8) ∧ (∀ j l, boundary j l k = 0) ∧ double k = 0 := by
  decide

private def extra₂ (j : Fin 3) : Fin 16 := if j = 0 then 2 else 1
private def extra₁ (j : Fin 3) : Fin 16 := if j = 0 then 4 else 1

private theorem left_points : ∀ k : Fin 16, types 1 2 12 k →
    (∀ j : Fin 3, j ≠ 2 → side j k = atom k 8 + atom k (extra₂ j)) ∧
    (∀ j l : Fin 3, j ≠ 2 → l ≠ 2 → j ≠ l → boundary j l k = atom k (extra₂ j)) ∧
    double k = atom k 12 := by unfold types; decide

private theorem right_points : ∀ k : Fin 16, types 1 4 10 k →
    (∀ j : Fin 3, j ≠ 1 → side j k = atom k 8 + atom k (extra₁ j)) ∧
    (∀ j l : Fin 3, j ≠ 1 → l ≠ 1 → j ≠ l → boundary j l k = atom k (extra₁ j)) ∧
    double k = atom k 10 := by unfold types; decide

/-- Two exterior ports of a pair are tight. Each reads unitary mass one;
either oriented exterior-only choice weighs the excess of the pair divided
by two. The same excess is the residual mass and its complement the trio. -/
theorem oriented (m : I → Fin 16) (z : I → ℝ) (F : Fin 3 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (T0 : F 0 = 1) (maj : F 1 = 1 ∨ F 2 = 1)
    (fully : F 1 = 1 ∧ F 2 = 1 → bucket m z 7 = 1 ∧ bucket m z 8 = 1 ∧
      ∀ i, 0 < z i → m i = 0 ∨ m i = 7 ∨ m i = 8)
    (left : F 1 = 1 → ∃ x ∈ Set.Icc (0 : ℝ) 1, x = (F 2 - 1) / 2 ∧
          bucket m z 1 = x ∧ bucket m z 2 = x ∧ bucket m z 7 = 1 - x ∧
          bucket m z 8 = 1 - x ∧ bucket m z 12 = x ∧
          (∀ i, 0 < z i → types 1 2 12 (m i)))
    (right : F 2 = 1 → ∃ x ∈ Set.Icc (0 : ℝ) 1, x = (F 1 - 1) / 2 ∧
          bucket m z 1 = x ∧ bucket m z 4 = x ∧ bucket m z 7 = 1 - x ∧
          bucket m z 8 = 1 - x ∧ bucket m z 10 = x ∧
          (∀ i, 0 < z i → types 1 4 10 (m i)))
    (p j l : Fin 3) (jp : j ≠ p) (lp : l ≠ p) (jl : j ≠ l)
    (exterior : ∀ a : Fin 3, a ≠ p → F a = 1) :
    let x := (F p - 1) / 2
    weight m z (side j) = 1 ∧ weight m z (boundary j l) = x ∧
      weight m z double = x ∧ bucket m z 7 = 1 - x := by
  dsimp only
  have tightp (h : F p = 1) : ∀ j, F j = 1 := fun j =>
    if e : j = p then e.symm ▸ h else exterior j e
  by_cases a : F p = 1
  · obtain ⟨b7,b8,hs⟩ := fully ⟨tightp a 1,tightp a 2⟩
    rw [a,sub_self,zero_div,sub_zero]
    refine ⟨(weight_congr m z hz (Q := fun k => atom k 8) (fun i hi => (full_points _ (hs i hi)).1 j)).trans b8, ?_, ?_, b7⟩
    · rw [weight_congr m z hz (Q := fun k => 0) (fun i hi => (full_points _ (hs i hi)).2.1 j l)]
      simp [weight]
    · rw [weight_congr m z hz (Q := fun k => 0) (fun i hi => (full_points _ (hs i hi)).2.2)]
      simp [weight]
  · rcases maj with h|h
    · have hp : p = 2 := by fin_cases p <;> first | exact rfl | exact False.elim (a T0) | exact False.elim (a h)
      subst p
      obtain ⟨x,_,hx,b1,b2,b7,b8,b12,hs⟩ := left h
      rw [← hx]
      have bx : bucket m z (extra₂ j) = x := by
        unfold extra₂
        split <;> assumption
      refine ⟨?_,?_,?_,b7⟩
      · rw [weight_congr m z hz (Q := fun k => atom k 8 + atom k (extra₂ j)) (fun i hi => (left_points _ (hs i hi)).1 j jp),
          weight_add]
        change bucket m z 8 + bucket m z (extra₂ j) = 1
        rw [b8,bx]; ring
      · exact (weight_congr m z hz (Q := fun k => atom k (extra₂ j)) (fun i hi => (left_points _ (hs i hi)).2.1 j l jp lp jl)).trans bx
      · exact (weight_congr m z hz (Q := fun k => atom k 12) (fun i hi => (left_points _ (hs i hi)).2.2)).trans b12
    · have hp : p = 1 := by fin_cases p <;> first | exact rfl | exact False.elim (a T0) | exact False.elim (a h)
      subst p
      obtain ⟨x,_,hx,b1,b4,b7,b8,b10,hs⟩ := right h
      rw [← hx]
      have bx : bucket m z (extra₁ j) = x := by
        unfold extra₁
        split <;> assumption
      refine ⟨?_,?_,?_,b7⟩
      · rw [weight_congr m z hz (Q := fun k => atom k 8 + atom k (extra₁ j)) (fun i hi => (right_points _ (hs i hi)).1 j jp),
          weight_add]
        change bucket m z 8 + bucket m z (extra₁ j) = 1
        rw [b8,bx]; ring
      · exact (weight_congr m z hz (Q := fun k => atom k (extra₁ j)) (fun i hi => (right_points _ (hs i hi)).2.1 j l jp lp jl)).trans bx
      · exact (weight_congr m z hz (Q := fun k => atom k 10) (fun i hi => (right_points _ (hs i hi)).2.2)).trans b10

theorem unit_at_full (m : I → Fin 16) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (b8 : bucket m z 8 = 1) (hs : ∀ i, 0 < z i → m i = 0 ∨ m i = 7 ∨ m i = 8)
    (j : Fin 3) : weight m z (side j) = 1 :=
  (weight_congr m z hz (Q := fun k => atom k 8) (fun i hi => (full_points _ (hs i hi)).1 j)).trans b8

end TIR3.LocalRegionWeights

#print axioms TIR3.LocalRegionWeights.oriented
#print axioms TIR3.LocalRegionWeights.unit_at_full
