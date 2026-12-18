import TIR3BlockLocalization

open scoped BigOperators
open Finset

namespace TIR3.Support

noncomputable section

variable {O I D : Type*} [Fintype O] [DecidableEq O] [Fintype I] [Fintype D] [DecidableEq D]

def unitMask (p : O) (a : F) : O → F := fun x => if x = p then a else 0

def dot (m : O → F) : (O → F) →ₗ[F] F where
  toFun x := ∑ p, x p * m p
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' a x := by simp [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

def trace (col : I → O → F) : (O → F) →ₗ[F] (I → F) :=
  LinearMap.pi (fun i => dot (col i))

def maskParity : (O → F) →ₗ[F] F := dot (fun _ => 1)

theorem dot_recovers_functional (g : (O → F) →ₗ[F] F) (x : O → F) :
    dot (fun o => g (unitMask o 1)) x = g x := by
  change (∑ o, x o * g (unitMask o 1)) = g x
  have E (o : O) : x o * g (unitMask o 1) = g (unitMask o (x o)) := by
    have H : x o • (unitMask o (1:F)) = unitMask o (x o) := by
      ext k
      by_cases h : k = o
      · subst k; simp [unitMask]
      · simp [unitMask,h]
    rw [← H, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun o _ => E o), ← map_sum]
  congr 1
  ext o
  simp [unitMask,Finset.sum_ite_eq]

theorem trace_projection_realized (col : I → O → F) (block : I → D)
    (U : D → Submodule F (O → F)) (hi : iSupIndep U)
    (hs : ∀ i, col i ∈ U (block i)) (H : O → F) (b : D) :
    ∃ H' : O → F, trace col H' = project block b (trace col H) := by
  obtain ⟨g, hg⟩ := project_evaluations U col block hi hs (dot H) b
  refine ⟨fun o => g (unitMask o 1), ?_⟩
  ext i
  have E (x y : O → F) : dot x y = dot y x := by
    change (∑ p, y p * x p) = ∑ p, x p * y p
    simp [mul_comm]
  change dot (col i) _ = if block i = b then dot (col i) H else 0
  rw [E, dot_recovers_functional, hg, E H (col i)]

theorem odd_unit_mask_one_block (col : I → O → F) (block : I → D)
    (U : D → Submodule F (O → F)) (hi : iSupIndep U)
    (hs : ∀ i, col i ∈ U (block i)) (z : I → ℝ)
    (hz : ∀ i, 0 < z i)
    (hodd : ∀ H, maskParity H = 1 → 1 ≤ cost z (trace col H))
    (H : O → F) (ho : maskParity H = 1) (hc : cost z (trace col H) = 1) :
    ∃ b : D, ∀ i, trace col H i ≠ 0 → block i = b := by
  classical
  let T := trace col
  have ker_le : (LinearMap.ker T) ≤ LinearMap.ker (maskParity (O := O)) := by
    intro x h
    change maskParity x = 0
    by_contra hn
    have hp : maskParity x = 1 := by revert hn; generalize maskParity x = j; fin_cases j <;> simp
    have hh := hodd x hp
    change T x = 0 at h
    change 1 ≤ cost z (T x) at hh
    rw [h] at hh
    norm_num [cost] at hh
  let ell : (LinearMap.range T) →ₗ[F] F := ((LinearMap.ker T).liftQ maskParity ker_le).comp
    T.quotKerEquivRange.symm.toLinearMap
  have h_ell (u : O → F) : ell (T.rangeRestrict u) = maskParity u := by
    change (LinearMap.ker T).liftQ maskParity ker_le (T.quotKerEquivRange.symm ⟨T u, ⟨u,rfl⟩⟩) = _
    rw [T.quotKerEquivRange_symm_apply_image]
    rfl
  apply odd_unit_localizes z block (LinearMap.range T) ell _ _ hz (T.rangeRestrict H) (by rwa [h_ell]) hc
  · intro b y hy
    obtain ⟨u,rfl⟩ := hy
    exact trace_projection_realized col block U hi hs u b
  · rintro ⟨y,hy⟩ hoy
    obtain ⟨u, rfl⟩ := hy
    change ell (T.rangeRestrict u) = 1 at hoy
    exact hodd u ((h_ell u).symm.trans hoy)

theorem occurrence_rows_one_block (col : I → O → F) (block : I → D)
    (U : D → Submodule F (O → F)) (hi : iSupIndep U)
    (hs : ∀ i, col i ∈ U (block i)) (z : I → ℝ)
    (hz : ∀ i, 0 < z i) (hodd : ∀ H, maskParity H = 1 → 1 ≤ cost z (trace col H))
    (deg : ∀ p : O, cost z (fun i => col i p) = 1) (p : O) :
    ∃ b : D, ∀ i, col i p ≠ 0 → block i = b := by
  have eo : maskParity (unitMask p 1) = 1 := by
    change (∑ x, unitMask p 1 x * 1) = 1
    simp [unitMask,Finset.sum_ite_eq']
  have E : trace col (unitMask p 1) = fun i => col i p := by
    ext i
    change (∑ x, unitMask p 1 x * col i x) = col i p
    have equality (x : O) : unitMask p 1 x * col i x =
        if x = p then col i p else 0 := by
      by_cases h : x = p <;> simp [unitMask,h]
    simp_rw [equality]
    simp
  have H := odd_unit_mask_one_block col block U hi hs z hz hodd (unitMask p 1) eo
    (by rw [E]; exact deg p)
  simpa only [E] using H

#print axioms trace_projection_realized
#print axioms odd_unit_mask_one_block
#print axioms occurrence_rows_one_block

end
end TIR3.Support
