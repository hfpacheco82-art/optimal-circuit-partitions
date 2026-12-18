import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace TIR3.MetricMoments
noncomputable section
open scoped BigOperators
open Classical
variable {J X A : Type*} [Fintype X] [Fintype A]

universe u
/-- A fixed-length deterministic sequence of real scalar queries with arbitrary branching. -/
inductive Protocol (J : Type u) : ℕ → Type u
| stop : Protocol J 0
| step {n : ℕ} (j : J) (next : ℝ → Protocol J n) : Protocol J (n+1)

def Protocol.chosen (ans : J → ℝ) : {n : ℕ} → Protocol J n → Fin n → J
| _, .stop => Fin.elim0
| _, .step j next => Fin.cases j ((next (ans j)).chosen ans)

def Protocol.transcript (ans : J → ℝ) : {n : ℕ} → Protocol J n → List ℝ
| _, .stop => []
| _, .step j next => ans j :: (next (ans j)).transcript ans

theorem Protocol.transcript_eq {n : ℕ} (P : Protocol J n) (a b : J → ℝ)
    (h : ∀ i, a (P.chosen a i) = b (P.chosen a i)) :
    P.transcript a = P.transcript b := by
  induction n with
  | zero => cases P; rfl
  | succ n IH =>
    cases P with
    | step j next =>
      have he : a j = b j := h 0
      have hs : (next (a j)).transcript a = (next (a j)).transcript b :=
        IH (next (a j)) (fun i => h i.succ)
      simp only [Protocol.transcript]
      rw [← he,hs]

def IsLaw (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

theorem invisible_direction {n : ℕ} (h : n < Fintype.card A)
    (f : (A → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ v, v ≠ 0 ∧ f v = 0 := by
  by_contra! hn
  have hK : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    by_contra hh
    exact hn v hh hv
  have hd := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hK)
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

/-- Positivity and normalisation survive a small nonzero movement in any mass-zero direction. -/
theorem perturb_positive {p d : X → ℝ} (hp : IsLaw p)
    (hpos : ∀ x, 0 < p x) (hd : ∑ x, d x = 0) :
    ∃ t : ℝ, 0 < t ∧ IsLaw (p + t • d) := by
  let f (x : X) := (|d x| + 1) / p x
  let t := (1 + ∑ x, f x)⁻¹
  have hf (x) : 0 < f x := div_pos (by positivity) (hpos x)
  have hS : 0 ≤ ∑ x, f x := Finset.sum_nonneg fun i _ => (hf i).le
  have hD : 0 < 1 + ∑ x, f x := by linarith
  have ht : 0 < t := inv_pos.2 hD
  refine ⟨t,ht,fun x => ?_,?_⟩
  · have H := Finset.single_le_sum (fun i _ => (hf i).le) (Finset.mem_univ x)
    have H' : f x ≤ 1 + ∑ i, f i := by linarith
    have he : t ≤ (f x)⁻¹ := inv_anti₀ (hf x) H'
    have hc := (le_div_iff₀ (show (0 : ℝ) < |d x|+1 by positivity)).mp
      (show t ≤ p x/(|d x|+1) by simpa [f,inv_div] using he)
    have hs := mul_le_mul_of_nonneg_left (neg_abs_le (d x)) ht.le
    change 0 ≤ p x + t*d x
    linarith
  · simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,hp.2,hd]

/-- A lower bound for any deterministic real-valued protocol, even with
unrestricted branching functions, once target directions have been embedded. -/
theorem adaptive_lower_bound {n : ℕ} (h : n < Fintype.card A)
    (Q : J → ((X → ℝ) →ₗ[ℝ] ℝ)) (T : (X → ℝ) →ₗ[ℝ] (A → ℝ))
    (E : (A → ℝ) →ₗ[ℝ] (X → ℝ))
    (hT : ∀ v, T (E v) = v) (hE : ∀ v, ∑ x, E v x = 0)
    (p : X → ℝ) (hp : IsLaw p) (hpos : ∀ x, 0 < p x)
    (P : Protocol J n) :
    ∃ q, IsLaw q ∧ P.transcript (fun j => Q j p) = P.transcript (fun j => Q j q) ∧ T p ≠ T q := by
  let a (j : J) := Q j p
  let g : (A → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => (Q (P.chosen a i)).comp E
  obtain ⟨v,hv,hq⟩ := invisible_direction h g
  obtain ⟨t,ht,htlaw⟩ := perturb_positive hp hpos (hE v)
  let q := p + t • E v
  refine ⟨q,htlaw,P.transcript_eq _ _ (fun i => ?_),?_⟩
  · have hi : Q (P.chosen a i) (E v) = 0 := congrFun hq i
    simp [a,q,map_add,map_smul,hi]
  · intro H
    have H' : T p = T p + t • v := by simpa [q,map_add,map_smul,hT] using H
    exact hv ((smul_eq_zero.mp (add_left_cancel (by simpa using H'.symm : T p + t • v = T p + 0))).resolve_left ht.ne')

#print axioms Protocol.transcript_eq
#print axioms adaptive_lower_bound
end
end TIR3.MetricMoments
