import CP07V96ExactSpectrum
import CP07V98Switch

namespace AM11.V98
open TIR2.CP07.V96
open Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {E L R : Type*} [Fintype L] [Fintype R]
variable (p : E → L) (q : E → R) (u : L) (v : R)

def lefts (c : OverlapComponents p q) :=
  Finset.univ.filter fun a => overlapComponent p q (.inl a) = c

def rights (c : OverlapComponents p q) :=
  Finset.univ.filter fun b => overlapComponent p q (.inr b) = c

theorem count_left_erase (c : OverlapComponents p q) :
    (componentCounts p q u v c).left = ((lefts p q c).erase u).card := by
  have he : (((lefts p q c).erase u).map Function.Embedding.inl) =
      pieceSet p q u v c 0 := by
    ext x; cases x with
    | inl a => by_cases h : a = u <;> simp [h,lefts,pieceSet,pieceType]
    | inr b => by_cases h : b = v <;> simp [h,lefts,pieceSet,pieceType]
  rw [componentCounts,← he,Finset.card_map]

theorem count_right_erase (c : OverlapComponents p q) :
    (componentCounts p q u v c).right = ((rights p q c).erase v).card := by
  have he : (((rights p q c).erase v).map Function.Embedding.inr) =
      pieceSet p q u v c 1 := by
    ext x; cases x with
    | inl a => by_cases h : a = u <;> simp [h,rights,pieceSet,pieceType]
    | inr b => by_cases h : b = v <;> simp [h,rights,pieceSet,pieceType]
  rw [componentCounts,← he,Finset.card_map]

theorem count_left (c : OverlapComponents p q) :
    (componentCounts p q u v c).left =
      (lefts p q c).card - (if overlapComponent p q (.inl u) = c then 1 else 0) := by
  rw [count_left_erase]
  by_cases h : overlapComponent p q (.inl u) = c
  · rw [if_pos h,Finset.card_erase_of_mem (by simp [lefts,h])]
  · rw [if_neg h,Finset.erase_eq_of_not_mem (by simp [lefts,h]),Nat.sub_zero]

theorem count_right (c : OverlapComponents p q) :
    (componentCounts p q u v c).right =
      (rights p q c).card - (if overlapComponent p q (.inr v) = c then 1 else 0) := by
  rw [count_right_erase]
  by_cases h : overlapComponent p q (.inr v) = c
  · rw [if_pos h,Finset.card_erase_of_mem (by simp [rights,h])]
  · rw [if_neg h,Finset.erase_eq_of_not_mem (by simp [rights,h]),Nat.sub_zero]

theorem count_free (c : OverlapComponents p q) :
    (componentCounts p q u v c).free = true ↔
      overlapComponent p q (.inl u) = c ∨ overlapComponent p q (.inr v) = c := by
  change decide (pieceSet p q u v c 2).Nonempty = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx⟩
    have H := (Finset.mem_filter.mp hx).2
    rcases (pieceType_pass u v x).mp H.2 with rfl|rfl
    · exact Or.inl H.1
    · exact Or.inr H.1
  · rintro (h|h)
    · exact ⟨.inl u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,(pieceType_pass u v _).mpr (Or.inl rfl)⟩⟩
    · exact ⟨.inr v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,(pieceType_pass u v _).mpr (Or.inr rfl)⟩⟩

#print axioms count_left
#print axioms count_right
#print axioms count_free

end
end AM11.V98
