import TIR3BalancedArticle
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open scoped BigOperators Classical
namespace TIR3.RegionDimension

variable {V I : Type*} [Fintype V] [Fintype I]

noncomputable def coverage (R : I → V → Prop) : (I → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun w v := ∑ i, if R i v then w i else 0
  map_add' x y := by
    funext v
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : R i v <;> simp [h]
  map_smul' a x := by
    funext v
    change (∑ i, if R i v then a * x i else 0) = a * (∑ i, if R i v then x i else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : R i v <;> simp [h]

noncomputable def single (s : V → I) (y : V → ℝ) (i : I) :=
  ∑ v, if s v = i then y v else 0

def weights (A : (I → ℝ) →ₗ[ℝ] (V → ℝ)) (b : V → ℝ) : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ A x = b}

variable (R : I → V → Prop) (s : V → I)
variable (hs : ∀ u v, R (s u) v ↔ u = v)
include hs

theorem coverage_single (y : V → ℝ) :
    coverage R (single s y) = y := by
  classical
  funext v
  change (∑ i, if R i v then ∑ u, if s u = i then y u else 0 else 0) = _
  have E (i : I) : (if R i v then ∑ u, if s u = i then y u else 0 else 0) =
      ∑ u, if s u = i then (if R (s u) v then y u else 0) else 0 := by
    by_cases h : R i v
    · rw [if_pos h]
      apply Finset.sum_congr rfl
      intro u _
      by_cases e : s u = i <;> simp [e,h]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro u _
      by_cases e : s u = i <;> simp [e,h]
  simp_rw [E]
  rw [Finset.sum_comm]
  simp [hs]

theorem coverage_surjective : Function.Surjective (coverage R) :=
  fun y => ⟨single s y, coverage_single R s hs y⟩

theorem positive_weights :
    ∃ p ∈ weights (coverage R) (fun _ => 1), ∀ i, 0 < p i := by
  classical
  let e : ℝ := ((Fintype.card I : ℝ) + 1)⁻¹
  have ep : 0 < e := by dsimp [e]; positivity
  let x : I → ℝ := fun _ => e
  let y : V → ℝ := fun v => 1 - coverage R x v
  have yn (v : V) : 0 ≤ y v := by
    have H : coverage R x v ≤ (Fintype.card I : ℝ) * e := by
      change (∑ i : I, if R i v then e else 0) ≤ _
      calc
        _ ≤ ∑ _i : I, e := Finset.sum_le_sum (fun i _ => by split <;> linarith)
        _ = _ := by simp
    have L : (Fintype.card I : ℝ) * e ≤ 1 := by
      dsimp [e]
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (by linarith)
    exact sub_nonneg.mpr (H.trans L)
  refine ⟨x + single s y, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · exact add_nonneg ep.le (Finset.sum_nonneg (fun v _ => by split <;> simp [yn]))
  · rw [map_add, coverage_single R s hs]
    funext v
    change coverage R x v + (1 - coverage R x v) = 1
    ring
  · exact add_pos_of_pos_of_nonneg ep (Finset.sum_nonneg (fun v _ => by split <;> simp [yn]))

omit hs in
theorem span_weights (A : (I → ℝ) →ₗ[ℝ] (V → ℝ)) (b : V → ℝ)
    (p : I → ℝ) (hp : A p = b) (pos : ∀ i, 0 < p i) :
    vectorSpan ℝ (weights A b) = LinearMap.ker A := by
  classical
  have pm : p ∈ weights A b := ⟨fun i => (pos i).le,hp⟩
  rw [vectorSpan_eq_span_vsub_set_right ℝ pm]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change A (x - p) = 0
    rw [map_sub,hx.2,hp,sub_self]
  · intro d hd
    change A d = 0 at hd
    let K : ℝ := ∑ i, |d i| / p i
    have kn : 0 ≤ K := Finset.sum_nonneg (fun i _ => div_nonneg (abs_nonneg _) (pos i).le)
    let e : ℝ := (K + 1)⁻¹
    have ep : 0 < e := by dsimp [e]; positivity
    have w : p + e • d ∈ weights A b := by
      refine ⟨fun i => ?_,by rw [map_add,map_smul,hp,hd,smul_zero,add_zero]⟩
      have hb : |d i| / p i ≤ K := Finset.single_le_sum (f := fun i => |d i| / p i)
        (fun i _ => div_nonneg (abs_nonneg _) (pos i).le) (Finset.mem_univ _)
      have hd' : -d i ≤ (K + 1) * p i :=
        (neg_le_abs _).trans ((div_le_iff₀ (pos i)).mp (hb.trans (by linarith)))
      have E : e * (-d i) ≤ p i := by
        calc
          _ ≤ e * ((K + 1) * p i) := mul_le_mul_of_nonneg_left hd' ep.le
          _ = p i := by rw [← mul_assoc]; simp [e,ne_of_gt (show 0 < K + 1 by linarith)]
      change 0 ≤ p i + e * d i
      rw [mul_neg] at E
      linarith
    have W : e • d ∈ Submodule.span ℝ ((· -ᵥ p) '' weights A b) := by
      apply Submodule.subset_span
      exact ⟨p + e • d,w,by change p + e • d - p = e • d; abel⟩
    have D := Submodule.smul_mem _ e⁻¹ W
    rwa [smul_smul, inv_mul_cancel₀ ep.ne',one_smul] at D

theorem dimension :
    Module.finrank ℝ (vectorSpan ℝ (weights (coverage R) (fun _ => 1))) =
      Fintype.card I - Fintype.card V := by
  obtain ⟨p,hp,pos⟩ := positive_weights R s hs
  rw [span_weights (coverage R) _ p hp.2 pos]
  have H := (coverage R).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (coverage_surjective R s hs),finrank_top] at H
  simp at H
  omega

end TIR3.RegionDimension

#print axioms TIR3.RegionDimension.coverage_surjective
#print axioms TIR3.RegionDimension.positive_weights
#print axioms TIR3.RegionDimension.span_weights
#print axioms TIR3.RegionDimension.dimension
