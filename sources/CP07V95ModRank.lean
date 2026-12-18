import CP05Witness146Read
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.ZMod.Basic

open Matrix
namespace TIR2.CP07.V95
noncomputable section

private theorem det_nonzero_full {K E : Type*} [Field K] [Fintype E] [DecidableEq E]
    (A : Matrix E E K) (h : A.rank = Fintype.card E) : A.det ≠ 0 := by
  have hr : LinearMap.range A.toLin' = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, Module.finrank_pi]
    exact h.ge
  obtain ⟨g,hg⟩ := A.toLin'.exists_rightInverse_of_surjective hr
  apply Matrix.det_ne_zero_of_right_inverse (B := g.toMatrix')
  have he := congrArg LinearMap.toMatrix' hg
  simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] using he

/-- A linearly independent family of integer rows modulo two remains
independent over the reals. The proof extracts a full square minor
from its binary column span, not a numerically checked rank. -/
theorem binary_independence_lifts {E I : Type*} [Fintype E] [Fintype I]
    (D : E → I → ℤ)
    (h : LinearIndependent (ZMod 2) (fun j i => (D j i : ZMod 2))) :
    LinearIndependent ℝ (fun j i => (D j i : ℝ)) := by
  classical
  let M : Matrix E I (ZMod 2) := fun j i => (D j i : ZMod 2)
  have hM : M.rank = Fintype.card E := LinearIndependent.rank_matrix h
  obtain ⟨C,c,hc,hspan,hli⟩ := exists_linearIndependent' (ZMod 2) M.col
  letI : Fintype C := Fintype.ofInjective c hc
  have hcard : Fintype.card C = Fintype.card E := by
    rw [← hM, M.rank_eq_finrank_span_cols,← hspan,finrank_span_eq_card hli]
  let e : E ≃ C := Fintype.equivOfCardEq hcard.symm
  let N : Matrix E E ℤ := fun i j => D i (c (e j))
  let N2 : Matrix E E (ZMod 2) := fun i j => (N i j : ZMod 2)
  have hn2 : N2.rank = Fintype.card E := by
    have hcol : LinearIndependent (ZMod 2) N2.col := by
      exact hli.comp e e.injective
    rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card hcol]
  have hn : N.det ≠ 0 := by
    intro hz
    have he := det_nonzero_full N2 hn2
    have H := RingHom.map_det (Int.castRingHom (ZMod 2)) N
    exact he (by simpa [N2,hz,Matrix.map_apply] using H.symm)
  let Nℝ : Matrix E E ℝ := fun i j => (N i j : ℝ)
  have hnℝ : Nℝ.det ≠ 0 := by
    have hm := RingHom.map_det (Int.castRingHom ℝ) N
    change (N.det : ℝ) = Nℝ.det at hm
    rw [← hm]
    exact_mod_cast hn
  have hrow : LinearIndependent ℝ Nℝ.row := by
    apply (linearIndependent_iff_card_eq_finrank_span).2
    rw [Set.finrank,← Matrix.rank_eq_finrank_span_row]
    symm
    exact Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hnℝ))
  let restrict : (I → ℝ) →ₗ[ℝ] E → ℝ := LinearMap.funLeft ℝ ℝ (fun j => c (e j))
  exact LinearIndependent.of_comp restrict hrow

theorem binary_rank_le_real {F I : Type*} [Fintype F] [Fintype I] (D : F → I → ℤ) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun j i => (D j i : ZMod 2))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j i => (D j i : ℝ))) := by
  classical
  obtain ⟨B,b,hb,hspan,hli⟩ := exists_linearIndependent' (ZMod 2) (fun j i => (D j i : ZMod 2))
  letI : Fintype B := Fintype.ofInjective b hb
  have hliℝ := binary_independence_lifts (fun j => D (b j)) hli
  rw [← hspan,finrank_span_eq_card hli,← finrank_span_eq_card hliℝ]
  exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨b j,rfl⟩))

#print axioms binary_independence_lifts
#print axioms binary_rank_le_real
end
end TIR2.CP07.V95
