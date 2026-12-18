import M06V73Intersections

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core

namespace M06.V73
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

/-- From exact coverage and saturation, reconstruct both moments of the
actual family of supports. No assumption on the number of supports. -/
theorem reconstruction_moments (r : V → ℝ) (F : Finset (Finset V)) (x : Finset V → ℝ)
    (htotal : ∑ v, r v = 1)
    (hs : ∀ S ∈ F, cost G r S = 6)
    (hc : ∀ S ∈ F, (cut G S).card = S.card)
    (hcover : ∀ v, ∑ S ∈ F, (if v ∈ S then x S else 0) = 3) :
    (∑ S ∈ F, (S.card : ℝ) * x S) = 3 * Fintype.card V ∧
    (∑ S ∈ F, x S) = 3 + Fintype.card V / 2 := by
  have swap (f : V → ℝ) :
      ∑ S ∈ F, (∑ v ∈ S, f v) * x S = ∑ v, f v * (∑ S ∈ F, if v ∈ S then x S else 0) := by
    calc
      _ = ∑ S ∈ F, ∑ v, f v * (if v ∈ S then x S else 0) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.sum_mul]
        simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
        congr 1
        exact (Finset.filter_univ_mem S).symm
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
  have hs₁ := swap (fun _ => 1)
  have hs₂ := swap r
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,one_mul,hcover,
    Finset.card_univ] at hs₁
  rw [show (∑ v, r v * (∑ S ∈ F, if v ∈ S then x S else 0)) = 3 by
    simp_rw [hcover,← Finset.sum_mul,htotal,one_mul]] at hs₂
  have hw : ∑ S ∈ F, (6 * (∑ v ∈ S, r v) + S.card) * x S = ∑ S ∈ F, 6 * x S := by
    apply Finset.sum_congr rfl
    intro S hS
    congr 1
    have H := hs S hS
    rwa [cost,hc S hS] at H
  simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at hw
  constructor <;> linarith

theorem order_ten_cycle_obstruction (r : V → ℝ) (F : Finset (Finset V))
    (x : Finset V → ℝ) (htotal : ∑ v, r v = 1)
    (hs : ∀ S ∈ F, cost G r S = 6)
    (hc : ∀ S ∈ F, (cut G S).card = S.card)
    (h4 : ∀ S ∈ F, 4 ≤ S.card)
    (hx : ∀ S ∈ F, 0 ≤ x S)
    (hcover : ∀ v, ∑ S ∈ F, (if v ∈ S then x S else 0) = 3) :
    Fintype.card V ≠ 10 := by
  intro hn
  obtain ⟨h₁,h₀⟩ := reconstruction_moments G r F x htotal hs hc hcover
  have H := Finset.sum_le_sum (s := F) (fun S hS =>
    mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ S.card by exact_mod_cast h4 S hS) (hx S hS))
  rw [← Finset.mul_sum] at H
  rw [hn] at h₁ h₀
  norm_num at h₁ h₀
  linarith

/-- In the original four/five cycle coordinates the impossible fifth-cycle
mass is exactly minus two. -/
theorem reconstruct_four_five (a b : ℝ) (h0 : a + b = 8) (h1 : 4*a+5*b=30) :
    a = 10 ∧ b = -2 := by constructor <;> linarith

#print axioms M06.V73.reconstruction_moments
#print axioms M06.V73.order_ten_cycle_obstruction
#print axioms M06.V73.reconstruct_four_five
end M06.V73
