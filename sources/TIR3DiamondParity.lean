import TIR3AffineArticle
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff

open scoped BigOperators Classical
namespace TIR3.DiamondParity

abbrev New := Fin 4 × Fin 4
def stars : Finset New := Finset.univ.filter (fun p => p.2 = 3)
def trio (a : Fin 4) : Finset New := Finset.univ.filter (fun p => p.1 = a ∧ p.2 ≠ 3)

@[simp] theorem mem_stars (p : New) : p ∈ stars ↔ p.2 = 3 := by simp [stars]
@[simp] theorem mem_trio (p : New) (a : Fin 4) : p ∈ trio a ↔ p.1 = a ∧ p.2 ≠ 3 := by simp [trio]

variable {P : Type*} [DecidableEq P]

def hit (A B : Finset P) : ZMod 2 := (A ∩ B).card

theorem hit_odd (A B : Finset P) : hit A B = 1 ↔ Odd ((A ∩ B).card) := ZMod.eq_one_iff_odd

theorem hit_not_odd (A B : Finset P) : ¬ Odd ((A ∩ B).card) ↔ hit A B = 0 := by
  rw [← hit_odd]
  exact (by decide : ∀ x : ZMod 2, x ≠ 1 ↔ x = 0) _

theorem hit_sum (A B : Finset P) : hit A B = ∑ p ∈ B, if p ∈ A then 1 else 0 := by
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_comm]
  simp [hit]

theorem hit_xor (A B C : Finset P) : hit (symmDiff A B) C = hit A C + hit B C := by
  simp only [hit_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases a : p ∈ A <;> by_cases b : p ∈ B <;>
    simp [Finset.mem_symmDiff,a,b,show (1:ZMod 2)+1 = 0 by decide]

theorem hit_split {Q : Type*} [DecidableEq Q] (H : Finset (P ⊕ Q)) (A : Finset P) (B : Finset Q) :
    hit H (A.disjSum B) = hit H.toLeft A + hit H.toRight B := by
  have eq : H ∩ A.disjSum B = (H.toLeft ∩ A).disjSum (H.toRight ∩ B) := by
    ext (p|q) <;> simp
  simp [hit,eq,Finset.card_disjSum]

theorem part_new (H : Finset New) :
    hit H Finset.univ = hit H stars + ∑ a : Fin 4, hit H (trio a) := by
  have E (p : New) :
      (1 : ZMod 2) = (if p ∈ stars then 1 else 0) + ∑ a : Fin 4, if p ∈ trio a then 1 else 0 := by
    by_cases h : p.2 = 3
    · simp [h]
    · simp [h,Finset.sum_ite_eq]
  have H' (C : Finset New) : hit H C = ∑ p ∈ H, if p ∈ C then 1 else 0 := by
    rw [hit,Finset.inter_comm]
    exact hit_sum C H
  simp only [H']
  rw [Finset.sum_comm (s := Finset.univ) (t := H),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => by simpa only [Finset.mem_univ,if_true] using E p)

noncomputable def lift (D C : Finset P) : Finset (P ⊕ New) :=
  C.disjSum (if hit D C = 1 then stars else ∅)

noncomputable def repair (D : Finset P) (H : Finset (P ⊕ New)) : Finset P :=
  if hit H.toRight stars = 1 then symmDiff H.toLeft D else H.toLeft

theorem lift_injective (D : Finset P) : Function.Injective (lift D) :=
  fun _ _ h => by simpa only [lift,Finset.toLeft_disjSum] using congrArg Finset.toLeft h

theorem hit_lift (D C : Finset P) (H : Finset (P ⊕ New)) :
    hit H (lift D C) = hit (repair D H) C := by
  rw [lift,hit_split]
  unfold repair
  have zeroOrOne : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases zeroOrOne (hit D C) with a|a <;> rcases zeroOrOne (hit H.toRight stars) with b|b <;>
    simp only [a,b,zero_ne_one,if_false,if_true,hit_xor,add_zero]; all_goals first | rfl | simp [hit]

variable [Fintype P]

theorem repair_odd (D : Finset P) (hD : Odd D.card) (H : Finset (P ⊕ New))
    (hH : Odd H.card) (corners : ∀ a, ¬ Odd ((H.toRight ∩ trio a).card)) :
    Odd (repair D H).card := by
  have H0 : hit H ((Finset.univ : Finset P).disjSum (Finset.univ : Finset New)) = 1 :=
    (hit_odd _ _).2 (by rwa [Finset.univ_disjSum_univ,Finset.inter_univ])
  have D0 : hit D Finset.univ = 1 := (hit_odd _ _).2 (by rwa [Finset.inter_univ])
  have b0 (a : Fin 4) := (hit_not_odd _ _).mp (corners a)
  rw [hit_split,part_new] at H0
  simp only [b0,Finset.sum_const_zero,add_zero] at H0
  have E : hit (repair D H) Finset.univ = 1 := by
    unfold repair
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (hit H.toRight stars) with b|b
    · rw [b,if_neg (by decide : (0 : ZMod 2) ≠ 1)]
      simpa only [b,add_zero] using H0
    · rw [if_pos b,hit_xor,D0]
      simpa only [b] using H0
  have F := (hit_odd _ _).1 E
  rwa [Finset.inter_univ] at F

theorem odd_row_repair (D : Finset P) (hD : Odd D.card) (H : Finset (P ⊕ New)) (hH : Odd H.card) :
    (∃ a, Odd ((H ∩ (∅ : Finset P).disjSum (trio a)).card)) ∨
      (Odd (repair D H).card ∧ ∀ C : Finset P,
        Odd ((H ∩ lift D C).card) ↔ Odd (((repair D H) ∩ C).card)) := by
  classical
  by_cases h : ∃ a, Odd ((H ∩ (∅ : Finset P).disjSum (trio a)).card)
  · exact .inl h
  · apply Or.inr
    refine ⟨repair_odd D hD H hH (fun a g => h ⟨a,?_⟩),fun C => ?_⟩
    · have e := hit_split H (∅ : Finset P) (trio a)
      rw [show hit H.toLeft ∅ = 0 by simp [hit],zero_add] at e
      exact (hit_odd _ _).mp (e.trans ((hit_odd _ _).mpr g))
    · rw [← hit_odd,← hit_odd,hit_lift]

end TIR3.DiamondParity

#print axioms TIR3.DiamondParity.hit_lift
#print axioms TIR3.DiamondParity.odd_row_repair
