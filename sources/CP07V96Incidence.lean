import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators
open Finset

namespace TIR2.CP07.V96
noncomputable section
open Classical
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E]
abbrev Bit := ZMod 2

def edgeVec (l r : E → V) (e : E) : V → Bit :=
  (fun v => if l e = v then 1 else 0) + (fun v => if r e = v then 1 else 0)

def incidence (l r : E → V) : (E → Bit) →ₗ[Bit] (V → Bit) where
  toFun x := ∑ e, x e • edgeVec l r e
  map_add' x y := by simp [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c x := by simp [Pi.smul_apply, smul_sum, mul_smul]

def Step (l r : E → V) (u v : V) : Prop :=
  ∃ e, u = l e ∧ v = r e

def componentSetoid (l r : E → V) : Setoid V where
  r := Relation.EqvGen (Step l r)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h j => Relation.EqvGen.trans _ _ _ h j⟩

abbrev Components (l r : E → V) := Quotient (componentSetoid l r)

def component (l r : E → V) (v : V) : Components l r := Quotient.mk _ v

variable (l r : E → V)

theorem component_edge (e : E) : component l r (l e) = component l r (r e) :=
  Quotient.sound (.rel _ _ ⟨e, rfl, rfl⟩)

def vertexVec (u : V) : V → Bit := fun v => if u = v then 1 else 0

lemma edgeVec_eq (e : E) : edgeVec l r e = vertexVec (l e) + vertexVec (r e) := rfl

lemma sum_of_single (x : V → Bit) : ∑ v, x v • vertexVec v = x := by
  classical
  ext u
  rw [sum_apply]
  simp [vertexVec, Finset.sum_ite_eq']

private lemma add_self_fun (x : V → Bit) : x + x = 0 := by
  ext v
  change x v + x v = (0 : Bit)
  rw [← two_mul]
  have h : (2 : Bit) = 0 := by decide
  simp [h]

lemma edgeVec_mem_range (e : E) : edgeVec l r e ∈ LinearMap.range (incidence l r) := by
  classical
  refine ⟨vertexVec e, ?_⟩
  change (∑ j, vertexVec e j • edgeVec l r j) = edgeVec l r e
  simp [vertexVec, Finset.sum_ite_eq]

/-- Endpoints in one component have an explicit binary-edge witness by
concatenating walks: writing the range additively cancels each midpoint. -/
theorem reachable_pair_mem_range {u v : V} (h : Relation.EqvGen (Step l r) u v) :
    vertexVec u + vertexVec v ∈ LinearMap.range (incidence l r) := by
  induction h with
  | rel x y h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact edgeVec_mem_range l r e
  | refl x => rw [add_self_fun]; exact Submodule.zero_mem _
  | symm x y _ ih => simpa [add_comm] using ih
  | trans x y z _ _ ih₁ ih₂ =>
      have hh := Submodule.add_mem (LinearMap.range (incidence l r)) ih₁ ih₂
      rw [add_assoc, ← add_assoc (vertexVec y), add_self_fun, zero_add] at hh
      exact hh

def componentSum : (V → Bit) →ₗ[Bit] (Components l r → Bit) where
  toFun x c := ∑ v, if component l r v = c then x v else 0
  map_add' x y := by
    classical
    ext c
    change (∑ v, if component l r v = c then x v + y v else 0) =
      (∑ v, if component l r v = c then x v else 0) + ∑ v, if component l r v = c then y v else 0
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    split <;> simp_all
  map_smul' a x := by
    classical
    ext c
    change (∑ v, if component l r v = c then a * x v else 0) =
      a * ∑ v, if component l r v = c then x v else 0
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    split <;> simp_all

lemma componentSum_vertex (v : V) (c : Components l r) :
    componentSum l r (vertexVec v) c = if component l r v = c then 1 else 0 := by
  classical
  change (∑ w, if component l r w = c then (if v = w then (1 : Bit) else 0) else 0) = _
  rw [Finset.sum_eq_single v] <;> simp +contextual [eq_comm]

theorem componentSum_surjective : Function.Surjective (componentSum l r) := by
  classical
  have hc : Function.Surjective (component l r) := Quotient.mk''_surjective
  letI : Fintype (Components l r) := Fintype.ofSurjective _ hc
  intro y
  let q := hc.hasRightInverse.choose
  have hq : Function.RightInverse q (component l r) := hc.hasRightInverse.choose_spec
  refine ⟨∑ c, y c • vertexVec (q c), ?_⟩
  ext c
  simp [map_sum, map_smul, sum_apply, componentSum_vertex, hq, Finset.sum_ite_eq']
  simp [hq _, Finset.sum_ite_eq']

theorem incidence_range_eq_ker :
    LinearMap.range (incidence l r) = LinearMap.ker (componentSum l r) := by
  classical
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := hy
    rw [LinearMap.mem_ker]
    change componentSum l r (∑ e, x e • edgeVec l r e) = 0
    rw [map_sum]
    apply sum_eq_zero
    intro e he
    rw [map_smul]
    suffices h : componentSum l r (edgeVec l r e) = 0 by rw [h, smul_zero]
    ext c
    rw [edgeVec_eq, map_add, Pi.add_apply, componentSum_vertex, componentSum_vertex, component_edge]
    change (ite _ _ _ : Bit) + ite _ _ _ = 0
    split <;> decide
  · intro y hy
    have hc : Function.Surjective (component l r) := Quotient.mk''_surjective
    let q := hc.hasRightInverse.choose
    have hq : Function.RightInverse q (component l r) := hc.hasRightInverse.choose_spec
    have hh (v : V) : vertexVec v + vertexVec (q (component l r v)) ∈ LinearMap.range (incidence l r) := by
      exact reachable_pair_mem_range l r (Quotient.exact (hq (component l r v)).symm)
    have hmem : (∑ v, y v • (vertexVec v + vertexVec (q (component l r v)))) ∈
        LinearMap.range (incidence l r) :=
      Submodule.sum_mem _ (fun v _ => Submodule.smul_mem _ _ (hh v))
    simp only [smul_add, sum_add_distrib, sum_of_single] at hmem
    suffices hzero : (∑ v, y v • vertexVec (q (component l r v))) = 0 by simpa [hzero] using hmem
    have hcomp (c : Components l r) : (∑ v, if component l r v = c then y v else 0) = 0 :=
      congrFun (LinearMap.mem_ker.mp hy) c
    letI : Fintype (Components l r) := Fintype.ofSurjective _ hc
    have hsum : (∑ v, y v • vertexVec (q (component l r v))) =
        ∑ c, (∑ v, if component l r v = c then y v else 0) • vertexVec (q c) := by
      simp only [sum_smul]
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      simp_rw [ite_smul, zero_smul]
      simp [Finset.sum_ite_eq']
    rw [hsum]
    simp [hcomp]

theorem incidence_finrank [Fintype (Components l r)] :
    Module.finrank Bit (LinearMap.range (incidence l r)) = Fintype.card V - Fintype.card (Components l r) := by
  have h := LinearMap.finrank_range_add_finrank_ker (componentSum l r)
  rw [LinearMap.range_eq_top.mpr (componentSum_surjective l r), finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, ← incidence_range_eq_ker] at h
  omega

end
end TIR2.CP07.V96
