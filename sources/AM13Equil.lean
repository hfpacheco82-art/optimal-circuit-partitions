import CP07V98Switch
open scoped BigOperators
namespace CP07V98
noncomputable section
set_option linter.unusedSectionVars false
variable {P A B : Type*} [Fintype P] [DecidableEq P]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (left : P → A) (right : P → B)
variable (takeL : A → Bool) (takeR : B → Bool)
variable {E : Type*} (sig : P → E → ZMod 2)
theorem literal_component_balance_two
    (align : ∀ p, takeL (left p) = takeR (right p))
    (C : A → TIR2.M08.V88.LCols sig) (D : B → TIR2.M08.V88.LCols sig)
    (hC : ∀ a p, p ∈ (C a).val ↔ left p = a)
    (hD : ∀ b p, p ∈ (D b).val ↔ right p = b)
    (hcount : Fintype.card A = Fintype.card B)
    (a : A) (b : B) (same : takeL a = takeR b) (flag flag' : TIR2.M08.V88.LCols sig → ℝ)
    (hL : ∀ x, flag (C x) = if x = a then 1 else 0)
    (hR : ∀ x, flag (D x) = if x = b then 1 else 0)
    (hL' : ∀ x, flag' (C x) = if x = a then 1 else 0)
    (hR' : ∀ x, flag' (D x) = if x = b then 1 else 0)
    (hmax : ∀ z, TIR2.M08.V88.LiteralFeasible sig z →
      (∑ c, z c * flag c) = 1 → (∑ c, z c * flag' c) = 1 → (∑ c, z c) ≤ (Fintype.card A : ℝ)) :
    Fintype.card {a : A // takeL a = true} = Fintype.card {b : B // takeR b = true} := by
  classical
  obtain ⟨z,hz,hval,hzsum⟩ := literal_switch_feasible left right takeL takeR sig align C D hC hD
  obtain ⟨w,hw,hwval,hwsum⟩ := literal_switch_feasible right left takeR takeL sig
    (fun p => (align p).symm) D C hD hC
  have Z (f : TIR2.M08.V88.LCols sig → ℝ)
      (L : ∀ x, f (C x) = if x = a then 1 else 0)
      (R : ∀ x, f (D x) = if x = b then 1 else 0) : (∑ c, z c * f c) = 1 := by
    rw [hzsum f]
    simp_rw [L,R,subtype_single_indicator,same]
    cases takeR b <;> norm_num
  have W (f : TIR2.M08.V88.LCols sig → ℝ)
      (L : ∀ x, f (C x) = if x = a then 1 else 0)
      (R : ∀ x, f (D x) = if x = b then 1 else 0) : (∑ c, w c * f c) = 1 := by
    rw [hwsum f]
    simp_rw [L,R,subtype_single_indicator,same]
    cases takeR b <;> norm_num
  have H := hmax z hz (Z flag hL hR) (Z flag' hL' hR')
  have J := hmax w hw (W flag hL hR) (W flag' hL' hR')
  rw [hval] at H
  rw [hwval] at J
  have H' : Fintype.card (SwitchIndex takeL takeR) ≤ Fintype.card A := by exact_mod_cast H
  have J' : Fintype.card (SwitchIndex takeR takeL) ≤ Fintype.card A := by exact_mod_cast J
  have p := bool_parts takeL
  have q := bool_parts takeR
  simp only [SwitchIndex,Fintype.card_sum] at H' J'
  omega



#print axioms literal_component_balance_two
end
end CP07V98
