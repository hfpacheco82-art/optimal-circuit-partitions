import CP07V96ExactSpectrum
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open Finset
open TIR2.CP07.V96
namespace TIR2.AM13
noncomputable section
open Classical
set_option linter.unusedSectionVars false

variable {E L R : Type*} [Fintype L] [Fintype R]
variable (p : E → L) (q : E → R) (u : L) (v : R)

theorem closed_cast_add_pass {X : Type*} [Fintype X] (o : E → X) (a : X)
    (H : Finset E) :
    ((univ.filter (fun x => x ≠ a ∧ ((H.filter (o · = x)).card : Bit) = 1)).card : Bit) +
      ((H.filter (o · = a)).card : Bit) = (H.card : Bit) := by
  let f (x : X) := ((H.filter (o · = x)).card : Bit)
  have fcast (x : X) : (if f x = 1 then 1 else 0 : Bit) = f x := by
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (f x) with h|h <;> simp [h]
  have hC : (((univ.filter (fun x => x ≠ a ∧ f x = 1)).card : ℕ) : Bit) =
      ∑ x ∈ univ.erase a, f x := by
    have eq : ((univ.erase a).filter (fun x => f x = 1)) =
        univ.filter (fun x => x ≠ a ∧ f x = 1) := by ext x; simp
    rw [← eq,← sum_boole]
    exact sum_congr rfl (fun x _ => fcast x)
  change (((univ.filter (fun x => x ≠ a ∧ f x = 1)).card : ℕ) : Bit) + f a = _
  rw [hC,sum_erase_add _ _ (mem_univ a)]
  unfold f
  rw [← Nat.cast_sum]
  simpa using congrArg (fun n : ℕ => (n : Bit))
    (sum_card_fiberwise_eq_card_filter H (univ : Finset X) o)

def diffFlag (e : E) : Bit := (if p e = u then 1 else 0) + (if q e = v then 1 else 0)

def obsDiff (H : Finset E) : ℤ := (closedLeft p u H).card - ((closedRight q v H).card : ℤ)

theorem difference_parity (H : Finset E) :
    (obsDiff p q u v H : Bit) = ((H.filter (fun e => ¬(p e = u ↔ q e = v))).card : Bit) := by
  have two : ∀ h : Bit, -h = h := by decide
  have a := closed_cast_add_pass p u H
  have b := closed_cast_add_pass q v H
  change ((closedLeft p u H).card : Bit) + ((H.filter (p · = u)).card : Bit) = _ at a
  change ((closedRight q v H).card : Bit) + ((H.filter (q · = v)).card : Bit) = _ at b
  have c : ∀ h : Bit, h + h = 0 := by decide
  have d : ((closedLeft p u H).card : Bit) - ((closedRight q v H).card : Bit) =
      ((H.filter (p · = u)).card : Bit) + ((H.filter (q · = v)).card : Bit) := by
    calc
      _ = ((closedLeft p u H).card : Bit) + ((closedRight q v H).card : Bit) := by rw [sub_eq_add_neg,two]
      _ = (((closedLeft p u H).card : Bit) + ((H.filter (p · = u)).card : Bit)) +
          (((closedRight q v H).card : Bit) + ((H.filter (q · = v)).card : Bit)) +
          (((H.filter (p · = u)).card : Bit) + ((H.filter (q · = v)).card : Bit)) := by
            abel_nf
            simp [two_mul,c]
      _ = _ := by rw [a,b,c,zero_add]
  rw [obsDiff,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,d]
  simp only [← sum_boole,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hp : p e = u <;> by_cases hq : q e = v <;> simp [hp,hq,c]

def toggle (e : E) (H : Finset E) : Finset E := if e ∈ H then H.erase e else insert e H

theorem toggle_involutive (e : E) : Function.Involutive (toggle e) := by
  intro H
  by_cases h : e ∈ H
  · simp [toggle,h,insert_erase h]
  · simp [toggle,h,erase_insert h]

theorem toggle_parity (e : E) (he : ¬(p e = u ↔ q e = v)) (H : Finset E) :
    (obsDiff p q u v (toggle e H) : Bit) = (obsDiff p q u v H : Bit) + 1 := by
  rw [difference_parity,difference_parity]
  by_cases h : e ∈ H
  · have hin : e ∈ H.filter (fun i => ¬(p i = u ↔ q i = v)) := mem_filter.mpr ⟨h,he⟩
    rw [toggle,if_pos h,filter_erase,card_erase_of_mem hin]
    have hk : 1 ≤ (H.filter (fun i => ¬(p i = u ↔ q i = v))).card := card_pos.mpr ⟨e,hin⟩
    rw [Nat.cast_sub hk,Nat.cast_one]
    have hh : -(1 : Bit) = 1 := by decide
    rw [sub_eq_add_neg,hh]
  · rw [toggle,if_neg h,filter_insert,if_pos he,card_insert_of_not_mem
      (fun hh => h (mem_filter.mp hh).1),Nat.cast_add,Nat.cast_one]

variable [Fintype E]
theorem parity_classes_equinumerous (h : ∃ e, ¬(p e = u ↔ q e = v)) :
    Nat.card {H : Finset E // (obsDiff p q u v H : Bit) = 0} =
    Nat.card {H : Finset E // (obsDiff p q u v H : Bit) = 1} := by
  obtain ⟨e,he⟩ := h
  have I := toggle_involutive e
  apply Nat.card_congr
  exact
    {toFun := fun H => ⟨toggle e H.val,by rw [toggle_parity p q u v e he,H.property,zero_add]⟩
     invFun := fun H => ⟨toggle e H.val,by rw [toggle_parity p q u v e he,H.property]; decide⟩
     left_inv := fun H => Subtype.ext (I H.val)
     right_inv := fun H => Subtype.ext (I H.val)}

theorem all_even_iff_passages_agree :
    (∀ H : Finset E, (obsDiff p q u v H : Bit) = 0) ↔ ∀ e, p e = u ↔ q e = v := by
  constructor
  · intro h e
    by_contra he
    have H := h {e}
    rw [difference_parity,filter_singleton,if_pos he] at H
    exact (by decide : (1 : Bit) ≠ 0) H
  · intro h H
    rw [difference_parity]
    simp [h]

theorem exactly_half_masks_odd (h : ∃ e, ¬(p e = u ↔ q e = v)) :
    2 * Nat.card {H : Finset E // (obsDiff p q u v H : Bit) = 1} = 2 ^ Fintype.card E := by
  let Z := {H : Finset E // (obsDiff p q u v H : Bit) = 0}
  let O := {H : Finset E // (obsDiff p q u v H : Bit) = 1}
  have bit : ∀ t : Bit, t ≠ 0 → t = 1 := by decide
  let e : (Z ⊕ O) ≃ Finset E := {
    toFun := Sum.elim Subtype.val Subtype.val
    invFun H := if hz : (obsDiff p q u v H : Bit) = 0 then .inl ⟨H,hz⟩
      else .inr ⟨H,bit _ hz⟩
    left_inv := by
      intro x
      cases x with
      | inl z => simp [z.property]
      | inr o =>
        have hz : (obsDiff p q u v o.val : Bit) ≠ 0 := by rw [o.property]; decide
        simp [hz]
    right_inv := by intro H; dsimp; split <;> rfl }
  have eq := Nat.card_congr e
  have ways := parity_classes_equinumerous p q u v h
  change Nat.card Z = Nat.card O at ways
  have total : Nat.card (Finset E) = 2 ^ Fintype.card E := by
    rw [Nat.card_eq_fintype_card,Fintype.card_finset]
  rw [Nat.card_sum,ways,total] at eq
  change 2 * Nat.card O = _
  omega

#print axioms exactly_half_masks_odd

#print axioms difference_parity
#print axioms all_even_iff_passages_agree
#print axioms parity_classes_equinumerous
end
end TIR2.AM13
