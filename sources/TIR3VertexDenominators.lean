import TIR3Cramer
import TIR3DenominatorActiveRows
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped Matrix
namespace TIR3.Denominator

variable {n : ℕ} {J : Type*} [Fintype J]

def row (A : Matrix J (Fin n) ℤ) (j : J) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp (A.map (Int.castRingHom ℝ)).mulVecLin

theorem vertex_active_minor (A : Matrix J (Fin n) ℤ) (b : J → ℤ) (eq : J → Prop)
    (hA : ∀ j i, A j i = 0 ∨ A j i = 1) {z : Fin n → ℝ}
    (hz : z ∈ (feasible (row A) (fun j => (b j : ℝ)) eq).extremePoints ℝ) :
    ∃ j : Fin n → J, (∀ i, row A (j i) z = (b (j i) : ℝ)) ∧
      let C : Matrix (Fin n) (Fin n) ℤ := fun i k => A (j i) k
      C.det ≠ 0 ∧ |(C.det : ℝ)| ≤ (Real.sqrt n)^n ∧
        ∃ q : Fin n → ℚ, ∀ i, (q i : ℝ) = z i ∧ (q i).den ∣ C.det.natAbs := by
  classical
  let S : Set (Module.Dual ℝ (Fin n → ℝ)) := {f | ∃ j, row A j z = b j ∧ f = row A j}
  let W := Submodule.span ℝ S
  have hW : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro d hd
    rw [Submodule.mem_bot]
    apply active_kernel_zero _ _ _ hz
    intro j hj
    exact (Submodule.mem_dualCoannihilator d).mp hd _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  have hdim : Module.finrank ℝ W = n := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rwa [hW, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  obtain ⟨F,hF,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let e : Fin n ≃ Fin (Module.finrank ℝ W) := finCongr hdim.symm
  let G := F ∘ e
  have hG : ∀ i, ∃ j, row A j z = b j ∧ G i = row A j := fun i => hF (e i)
  choose j hj hGj using hG
  let C : Matrix (Fin n) (Fin n) ℤ := fun i k => A (j i) k
  let Cr := C.map (Int.castRingHom ℝ)
  have hCr (x : Fin n → ℝ) (i : Fin n) : Cr.mulVec x i = row A (j i) x := rfl
  have hker (d : Fin n → ℝ) (hd : Cr.mulVec d = 0) : d = 0 := by
    have h0 : ∀ f ∈ W, f d = 0 := by
      intro f hf
      have hr : Set.range G = Set.range F := e.surjective.range_comp F
      change f ∈ Submodule.span ℝ S at hf
      rw [← hspan, ← hr] at hf
      exact Submodule.span_induction (fun _ ⟨i,hi⟩ => by
        rw [← hi, hGj i, ← hCr]
        exact congrFun hd i) (by simp)
        (fun x y _ _ hx hy => by simp [hx,hy])
        (fun c x _ hx => by simp [hx]) hf
    have : d ∈ W.dualCoannihilator := (Submodule.mem_dualCoannihilator d).2 h0
    simpa [hW] using this
  have hi : Function.Injective Cr.mulVec := by
    have hh : LinearMap.ker Cr.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.mpr (by exact hker)
    exact LinearMap.ker_eq_bot.mp hh
  have hn : C.det ≠ 0 := by
    have hnr := (Matrix.isUnit_iff_isUnit_det Cr).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
    intro h
    have : Cr.det = 0 := by simpa [h] using ((Int.castRingHom ℝ).map_det C).symm
    exact hnr.ne_zero this
  exact ⟨j,hj,hn,cramer_binary C (b ∘ j) z (fun i k => hA (j i) k) hn (funext hj)⟩

theorem vertex_denominators (A : Matrix J (Fin n) ℤ) (b : J → ℤ) (eq : J → Prop)
    (hA : ∀ j i, A j i = 0 ∨ A j i = 1) {z : Fin n → ℝ}
    (hz : z ∈ (feasible (row A) (fun j => (b j : ℝ)) eq).extremePoints ℝ) :
    ∃ D : ℤ, D ≠ 0 ∧ |(D : ℝ)| ≤ (Real.sqrt n)^n ∧
      ∃ q : Fin n → ℚ, ∀ i, (q i : ℝ) = z i ∧ (q i).den ∣ D.natAbs := by
  obtain ⟨j,_,hj⟩ := vertex_active_minor A b eq hA hz
  let C : Matrix (Fin n) (Fin n) ℤ := fun i k => A (j i) k
  exact ⟨C.det,hj⟩

#print axioms vertex_active_minor
#print axioms vertex_denominators
end TIR3.Denominator
