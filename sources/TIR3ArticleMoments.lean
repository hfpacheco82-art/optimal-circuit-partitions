import TIR3MomentPhysical
import TIR3MasterClassification
import TIR3MomentQueryCount

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11 TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.MasterClassification
open TIR2.Walsh
open scoped BigOperators symmDiff

namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

def partMoment {e : E} {s t : V}
    (F : Finset (EdgeIndex (G := G) e) ≃ {Q // Admissible L e s t Q})
    (p : {Q // Admissible L e s t Q} → ℝ) (j : ℕ) (B : Finset (EdgeIndex (G := G) e)) : ℝ :=
  ∑ A, p (F A) * (CP07V98.radius (F A).val (F B).val / 2)^j

theorem original_catalogue_moments (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) :
    ∃ F : Finset (EdgeIndex (G := G) e) ≃ {Q // Admissible L e s t Q},
      (∀ A B, CP07V98.radius (F A).val (F B).val = (2 * (A ∆ B).card : ℝ)) ∧
      ∀ p j B, partMoment L F p j B =
        moment (p ∘ F ∘ (CP05Walsh.coords (Ω := EdgeIndex (G := G) e)).symm) j (CP05Walsh.coords B) := by
  obtain ⟨F,_,hF⟩ := article_exact_count_and_metric L e s t st hend bc
  refine ⟨F,hF,fun p j B => ?_⟩
  unfold partMoment moment
  rw [← (CP05Walsh.coords (Ω := EdgeIndex (G := G) e)).sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hF, coord_hamming]
  rw [mul_comm (2 : ℝ),mul_div_cancel_right₀ _ (by norm_num)]

theorem catalogue_identifiability (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G))
    (k : ℕ) (hk : 1 ≤ k) (hm : k ≤ Fintype.card (EdgeIndex (G := G) e)) :
    ∃ F : Finset (EdgeIndex (G := G) e) ≃ {Q // Admissible L e s t Q},
      ∀ p q : {Q // Admissible L e s t Q} → ℝ,
        (∀ j ≤ k, ∀ B, partMoment L F p j B = partMoment L F q j B) ↔
          ∀ A : Finset (EdgeIndex (G := G) e), A.card ≤ k →
            CP05Walsh.walsh (p ∘ F) A = CP05Walsh.walsh (q ∘ F) A := by
  obtain ⟨F,_,hF⟩ := original_catalogue_moments L e s t st hend bc
  refine ⟨F,fun p q => ?_⟩
  let C := CP05Walsh.coords (Ω := EdgeIndex (G := G) e)
  have hd (A : Finset (EdgeIndex (G := G) e)) : (degreeSupport (C A)).card = A.card := by
    have H := coord_hamming A (∅ : Finset (EdgeIndex (G := G) e))
    have h0 : C ∅ = 0 := by funext i; simp [C,CP05Walsh.coords]
    have hh : A ∆ (∅ : Finset (EdgeIndex (G := G) e)) = A := by ext i; simp [Finset.mem_symmDiff]
    simpa [C, h0,degreeSupport,hamming,hh] using H
  have hw (f : Finset (EdgeIndex (G := G) e) → ℝ) (A) :
      hat (f ∘ C.symm) (C A) = CP05Walsh.walsh f A := by
    unfold hat CP05Walsh.walsh
    rw [← C.sum_comp]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, C, ← CP05Walsh.chi_coords]
  simp_rw [hF]
  trans (∀ j ≤ k, moment (p ∘ F ∘ C.symm) j = moment (q ∘ F ∘ C.symm) j)
  · exact ⟨fun h j hj => funext fun b => C.apply_symm_apply b ▸ h j hj (C.symm b),
      fun h j hj B => congrFun (h j hj) (C B)⟩
  · rw [identifiability_all (by omega : 0 < Fintype.card (EdgeIndex (G := G) e))]
    constructor
    · intro h A ha
      have H := h (C A) (by simpa [hd] using ha)
      rw [show p ∘ F ∘ C.symm = (p ∘ F) ∘ C.symm by rfl,
        show q ∘ F ∘ C.symm = (q ∘ F) ∘ C.symm by rfl, hw, hw] at H
      exact H
    · intro h a ha
      obtain ⟨A,rfl⟩ := C.surjective a
      exact (hw (p ∘ F) A).trans ((h A (hd A ▸ ha)).trans (hw (q ∘ F) A).symm)

#print axioms original_catalogue_moments
#print axioms catalogue_identifiability
end
end TIR3.MetricMoments
