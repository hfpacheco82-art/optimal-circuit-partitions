import TIR3ComponentEquivalence
import TIR3DiamondArticle
import TIR3BinaryRankBound

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge TIR2.M08.V88 TIR2.V87.AM13
namespace TIR3.Support

variable {O I : Type*} [Fintype O] [DecidableEq O] [Fintype I]

def char (H : Finset O) (p : O) : F := if p ∈ H then 1 else 0

theorem mask_surj (v : O → F) : ∃ H : Finset O, char H = v := by
  classical
  refine ⟨Finset.univ.filter (fun p => v p = 1),?_⟩
  funext p
  have h : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases h (v p) with h | h <;> simp [char,h]

theorem trace_char (A : I → Finset O) (v : O → F) (i : I) :
    trace (fun i => char (A i)) v i = ∑ p ∈ A i, v p := by
  classical
  change (∑ p, v p * char (A i) p) = _
  rw [← show Finset.univ.filter (fun p => p ∈ A i) = A i by ext p; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ A i <;> simp [char,hp]

theorem sum_char (S H : Finset O) :
    (∑ p ∈ S, char H p) = (((H ∩ S).card : ℕ) : F) := by
  classical
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter, char]

theorem mask_odd (H : Finset O) : maskParity (char H) = 1 ↔ Odd H.card := by
  change (∑ p : O, char H p * 1) = 1 ↔ _
  simp only [mul_one]
  rw [sum_char Finset.univ H, Finset.inter_univ, ZMod.eq_one_iff_odd]

theorem trace_odd (A : I → Finset O) (H : Finset O) (i : I) :
    trace (fun i => char (A i)) (char H) i = 1 ↔ Odd (H ∩ A i).card := by
  rw [trace_char, sum_char, ZMod.eq_one_iff_odd]

theorem char_injective : Function.Injective (char : Finset O → O → F) := by
  intro S T h
  ext p
  have he := congrFun h p
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp_all [char]

theorem char_nonzero {S : Finset O} (hS : S.Nonempty) : char S ≠ 0 := by
  obtain ⟨p,hp⟩ := hS
  intro h
  have he := congrFun h p
  simpa [char,hp] using he

#print axioms mask_surj
#print axioms mask_odd
#print axioms trace_odd
#print axioms char_injective
#print axioms char_nonzero
end TIR3.Support
