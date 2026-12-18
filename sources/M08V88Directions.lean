import M08V88Cube
open scoped BigOperators
namespace TIR2.M08.V88
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finite_number_vertices {E : Type*} (P : (ι → Bool) → E) (L : E → ι → ℝ)
    (h : ∀ b i,L (P b) i=bits b i) :
    (Finset.univ.map ⟨P,distinct_vertices P L h⟩).card = 2^Fintype.card ι := by
  simp [Fintype.card_fun]

theorem independent_directions {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : (ι → Bool) → E) (L : ι → E →ₗ[ℝ] ℝ)
    (h : ∀ b i,L i (P b)=bits b i) :
    LinearIndependent ℝ (fun i : ι => P (fun j => decide (i=j)) - P (fun _ => false)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have H := congrArg (L i) ha
  simp only [map_sum,map_smul,map_sub,map_zero,smul_eq_mul,h,bits,
    Bool.false_eq_true,if_false,sub_zero,decide_eq_true_eq] at H
  simp [mul_ite,Finset.sum_ite_eq'] at H
  exact H

end
end TIR2.M08.V88
