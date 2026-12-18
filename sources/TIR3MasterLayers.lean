import TIR3MasterClassification
import Mathlib.Data.Finset.Powerset

open Finset
open scoped symmDiff

namespace TIR3.MasterClassification

theorem hamming_layers {U : Type*} [Fintype U] [DecidableEq U] (A : Finset U) (j : ℕ) :
    Nat.card {C : Finset U // (A ∆ C).card = j} = (Fintype.card U).choose j := by
  classical
  let F : {C : Finset U // (A ∆ C).card = j} ≃
      {D : Finset U // D ∈ (univ : Finset U).powersetCard j} :=
    { toFun := fun C => ⟨A ∆ C, mem_powersetCard.mpr ⟨subset_univ _,C.property⟩⟩
      invFun := fun D => ⟨A ∆ D,by rw [symmDiff_symmDiff_cancel_left]; exact (mem_powersetCard.mp D.property).2⟩
      left_inv := fun C => Subtype.ext (symmDiff_symmDiff_cancel_left A C.val)
      right_inv := fun D => Subtype.ext (symmDiff_symmDiff_cancel_left A D.val) }
  rw [Nat.card_congr F, Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard, card_univ]

open TIR2.V57.Geometry TIR2.V88.Separators TIR2.V80 TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

theorem article_exact_layers {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : Network V E} (L : Labelling G) (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G))
    (Q : {Q // Admissible L e s t Q}) (j : ℕ) :
    Nat.card {R : {R // Admissible L e s t R} // CP07V98.radius Q.val R.val = (2 * j : ℝ)} =
      (Fintype.card (EdgeIndex (G := G) e)).choose j := by
  classical
  obtain ⟨F,_,hr⟩ := article_exact_count_and_metric L e s t st hend bc
  let A := F.symm Q
  have H (C) : CP07V98.radius Q.val (F C).val = (2 * j : ℝ) ↔ (A ∆ C).card = j := by
    have H' := hr A C
    rw [show F A = Q from F.apply_symm_apply Q] at H'
    rw [H']
    constructor
    · intro h
      exact_mod_cast (show ((A ∆ C).card : ℝ) = (j : ℝ) by linarith)
    · intro h
      rw [h]
  let K : {C : Finset (EdgeIndex (G := G) e) // (A ∆ C).card = j} ≃
      {R : {R // Admissible L e s t R} // CP07V98.radius Q.val R.val = (2 * j : ℝ)} :=
    { toFun := fun C => ⟨F C,(H C).mpr C.property⟩
      invFun := fun R => ⟨F.symm R,(H (F.symm R)).mp (by rw [F.apply_symm_apply]; exact R.property)⟩
      left_inv := fun C => Subtype.ext (F.symm_apply_apply C.val)
      right_inv := fun R => Subtype.ext (F.apply_symm_apply R.val) }
  exact (Nat.card_congr K).symm.trans (hamming_layers A j)

end TIR3.MasterClassification

#print axioms TIR3.MasterClassification.article_exact_layers
