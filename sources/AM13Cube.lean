import AM11V98PhysicalFinal
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
namespace TIR2.AM13.Article
open scoped symmDiff

noncomputable section
open Classical

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/-- Translation by the centre is an involution, including the empty
coordinate set. This sends a distance layer to the sets of fixed size. -/
def layerEquiv (A : Finset I) (j : ℕ) :
    {B : Finset I // (A ∆ B).card = j} ≃ {B : Finset I // B.card = j} where
  toFun B := ⟨A ∆ B.val, B.property⟩
  invFun S := ⟨A ∆ S.val, by rw [symmDiff_symmDiff_cancel_left]; exact S.property⟩
  left_inv B := by apply Subtype.ext; exact symmDiff_symmDiff_cancel_left _ _
  right_inv S := by apply Subtype.ext; exact symmDiff_symmDiff_cancel_left _ _

theorem layer_card (A : Finset I) (j : ℕ) :
    Fintype.card {B : Finset I // (A ∆ B).card = j} = (Fintype.card I).choose j := by
  rw [Fintype.card_congr (layerEquiv A j)]
  exact Fintype.card_finset_len j

variable (P : Finset I → CP07V98.Partition Ω)

structure Cube : Prop where
  injective : Function.Injective P
  scaledHamming : ∀ A B, CP07V98.radius (P A) (P B) = (2 * (A ∆ B).card : ℝ)
  family_card : (Set.range P).ncard = 2 ^ Fintype.card I
  distance_layers : ∀ A (j : ℕ), {Q ∈ Set.range P | CP07V98.radius (P A) Q = (2 * j : ℝ)}.ncard =
      (Fintype.card I).choose j
  diameter_le : ∀ Q ∈ Set.range P, ∀ R ∈ Set.range P,
    CP07V98.radius Q R ≤ (2 * Fintype.card I : ℝ)
  diameter_attained : ∃ Q ∈ Set.range P, ∃ R ∈ Set.range P,
    CP07V98.radius Q R = (2 * Fintype.card I : ℝ)

theorem cube_of_hamming (d : ∀ A B, CP07V98.radius (P A) (P B) = (2 * (A ∆ B).card : ℝ)) :
    Cube P := by
  have inj : Function.Injective P := by
    intro A B he
    have H := d A B
    rw [he,CP07V98.radius_self] at H
    have Z : (A ∆ B).card = 0 := by exact_mod_cast (show ((A ∆ B).card : ℝ) = 0 by linarith)
    exact symmDiff_eq_bot.mp (show A ∆ B = ⊥ from Finset.card_eq_zero.mp Z)
  refine ⟨inj,d,?_,?_,?_,?_⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_finset]
  · intro A j
    have H : {Q ∈ Set.range P | CP07V98.radius (P A) Q = (2 * j : ℝ)} =
        P '' {B | (A ∆ B).card = j} := by
      ext Q
      simp only [Set.mem_setOf_eq,Set.mem_range,Set.mem_image]
      constructor
      · rintro ⟨⟨B,rfl⟩,h⟩
        rw [d] at h
        have h' : (A ∆ B).card = j := by
          exact_mod_cast (show ((A ∆ B).card : ℝ) = (j : ℝ) by linarith)
        exact ⟨B,h',rfl⟩
      · rintro ⟨B,h,rfl⟩
        exact ⟨⟨B,rfl⟩,by simp [d,h]⟩
    rw [H, Set.ncard_image_of_injective _ inj, Set.ncard_eq_toFinset_card,
      ← Fintype.card_coe]
    let V := {B : Finset I // (A ∆ B).card = j}
    exact (Fintype.card_congr
        ({ toFun := fun b => ⟨b.val, by simpa using b.property⟩
           invFun := fun b => ⟨b.val, by simpa using b.property⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl } : _ ≃ V)).trans (layer_card A j)
  · rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
    rw [d]
    have h := Finset.card_le_univ (A ∆ B)
    exact_mod_cast (Nat.mul_le_mul_left 2 h)
  · refine ⟨P ∅,⟨∅,rfl⟩,P Finset.univ,⟨Finset.univ,rfl⟩,?_⟩
    rw [d]
    rw [show (∅ : Finset I) ∆ Finset.univ = Finset.univ from bot_symmDiff _]
    simp

open TIR2.V88.Separators TIR2.Amigo05.V70

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)
variable (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
variable (hopen : ∀ i, ¬ Ends (M := M) s t i)

/-- Article cor:cube, literally on the partitions selected by one common
opening. Counts concern only the full exhibited family. -/
theorem physical_cube_of_opening :
    ∃ x y : Copy L, x.orig = s ∧ y.orig = t ∧ x.bits = y.bits ∧
      (∀ A : Finset I, ∀ j : Fin 3, N.nbr s j = t →
        ∀ c : SelectIndex M L A, flagAt (allColumn N sym c s) j = true ↔ c = cell M L A x) ∧
      Cube (physicalPartition M L N sym irr cub bc hs hopen x) := by
  obtain ⟨x,y,hx,hy,hxy,opening,rad,_⟩ :=
    physical_family_of_opening M L N sym irr cub bc hs hopen
  exact ⟨x,y,hx,hy,hxy,opening,cube_of_hamming _ rad⟩

#print axioms layerEquiv
#print axioms layer_card
#print axioms cube_of_hamming
#print axioms physical_cube_of_opening
end
end TIR2.AM13.Article
