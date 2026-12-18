import TIR3MomentExpansion

open scoped BigOperators
open TIR2.Walsh
namespace TIR3.MetricMoments
noncomputable section

variable {m : ℕ}

def cylinder (D : Finset (Fin m)) (x : G m) : ℝ :=
  if ∀ i ∈ D, x i ≠ 0 then 1 else 0

theorem chi_factor (a x : G m) :
    chi a x = ∏ i, bitSign (a i * x i) := by
  change bitSign (∑ i : Fin m, a i * x i) = _
  let S : Finset (Fin m) := Finset.univ
  change bitSign (∑ i ∈ S, a i * x i) = ∏ i ∈ S, bitSign (a i * x i)
  dsimp [S]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [bitSign]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, bitSign_add, ih]

theorem cylinder_factor (D : Finset (Fin m)) (x : G m) :
    cylinder D x = ∏ i : Fin m, (if i ∈ D ∧ x i = 0 then 0 else 1 : ℝ) := by
  classical
  by_cases h : ∀ i ∈ D, x i ≠ 0
  · rw [cylinder, if_pos h]
    symm
    apply Finset.prod_eq_one
    intro i _
    have hi : ¬(i ∈ D ∧ x i = 0) := fun ⟨hd,hx⟩ => h i hd hx
    simp [hi]
  · rw [cylinder, if_neg h]
    push_neg at h
    obtain ⟨i,hi,hx⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hx])

def localCoeff (on : Prop) [Decidable on] (a : ZMod 2) : ℝ :=
  ∑ x : ZMod 2, (if on ∧ x = 0 then 0 else 1) * bitSign (a*x)

theorem localCoeff_eval (on : Prop) [Decidable on] (a : ZMod 2) :
    localCoeff on a = if on then bitSign a else if a = 0 then 2 else 0 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hu : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  unfold localCoeff
  rw [hu, Finset.sum_insert (by simpa using h01), Finset.sum_singleton]
  rcases h a with ha | ha <;> by_cases hb : on <;> norm_num [ha,hb,bitSign,h01,Ne.symm h01]

theorem cylinder_spectrum (D : Finset (Fin m)) (a : G m) :
    hat (cylinder D) a =
      ∏ i : Fin m, if i ∈ D then bitSign (a i) else if a i = 0 then 2 else 0 := by
  unfold hat
  simp_rw [chi_factor,cylinder_factor,← Finset.prod_mul_distrib]
  rw [show (∑ x : G m, ∏ i : Fin m,
    (if i ∈ D ∧ x i = 0 then 0 else 1) * bitSign (a i * x i)) =
      ∏ i : Fin m, localCoeff (i ∈ D) (a i) from by
    unfold localCoeff
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]]
  simp only [localCoeff_eval]

#print axioms cylinder_spectrum
end
end TIR3.MetricMoments
