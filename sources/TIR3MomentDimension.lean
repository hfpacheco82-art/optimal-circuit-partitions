import TIR3MomentRecover
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Powerset

open scoped BigOperators
open TIR2.Walsh
namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {m : ℕ}

def degreeEquiv : G m ≃ Finset (Fin m) where
  toFun := degreeSupport
  invFun S i := if i ∈ S then 1 else 0
  left_inv a := by
    funext i
    have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases h (a i) with ha | ha <;> simp [degreeSupport,ha]
  right_inv S := by ext i; by_cases hi : i ∈ S <;> simp [degreeSupport,hi]

def DegreeBand (m lo hi : ℕ) := {a : G m // (degreeSupport a).card ∈ Finset.Icc lo hi}
noncomputable instance (m lo hi : ℕ) : Fintype (DegreeBand m lo hi) := by
  unfold DegreeBand
  infer_instance

def degreeBandEquiv (m lo hi : ℕ) :
    DegreeBand m lo hi ≃
      (Σ j : ↥(Finset.Icc lo hi), ↥((Finset.univ : Finset (Fin m)).powersetCard j.val)) where
  toFun a := ⟨⟨(degreeSupport a.val).card,a.property⟩,
    ⟨degreeSupport a.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩⟩
  invFun a := ⟨degreeEquiv.symm a.2.val, by
    have h := (Finset.mem_powersetCard.mp a.2.property).2
    change (degreeEquiv (degreeEquiv.symm a.2.val)).card ∈ _
    rw [degreeEquiv.apply_symm_apply,h]
    exact a.1.property⟩
  left_inv a := Subtype.ext (degreeEquiv.symm_apply_apply a.val)
  right_inv a := by
    obtain ⟨⟨j,hj⟩,⟨s,hs⟩⟩ := a
    have h := (Finset.mem_powersetCard.mp hs).2
    change s.card = j at h
    subst j
    simp only [degreeEquiv] at *
    have he : degreeSupport (degreeEquiv.symm s) = s := degreeEquiv.apply_symm_apply s
    exact Sigma.subtype_ext (Subtype.ext (congrArg Finset.card he)) he

theorem degree_band_count (lo hi : ℕ) :
    Fintype.card (DegreeBand m lo hi) = ∑ j ∈ Finset.Icc lo hi, m.choose j := by
  rw [Fintype.card_congr (degreeBandEquiv m lo hi),Fintype.card_sigma]
  simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact (Finset.sum_attach (Finset.Icc lo hi) (fun j => m.choose j))

def hatLinear : (G m → ℝ) →ₗ[ℝ] (G m → ℝ) where
  toFun := hat
  map_add' p q := by ext a; simp [hat, add_mul,Finset.sum_add_distrib]
  map_smul' c p := by ext a; simp [hat, mul_assoc,Finset.mul_sum]

theorem hat_inj : Function.Injective (hat (h := m)) := by
  intro p q H
  funext x
  apply mul_left_cancel₀ (show (Fintype.card (G m) : ℝ) ≠ 0 by rw [card_G]; positivity)
  rw [← inversion p x, ← inversion q x,H]

def hatEquiv : (G m → ℝ) ≃ₗ[ℝ] (G m → ℝ) :=
  let h : Function.Injective (hatLinear (m := m)) := hat_inj
  LinearEquiv.ofBijective hatLinear ⟨h, LinearMap.injective_iff_surjective.mp h⟩

def allMomentKernel (m k : ℕ) : Submodule ℝ (G m → ℝ) where
  carrier := {p | ∀ j ≤ k, moment p j = 0}
  add_mem' := by
    intro p q hp hq j hj
    have hp' := congrFun (hp j hj) 
    have hq' := congrFun (hq j hj)
    funext b
    have h1 := hp' b
    have h2 := hq' b
    simp only [moment,Pi.zero_apply] at h1 h2
    simp [moment,Pi.add_apply,add_mul,Finset.sum_add_distrib,h1,h2]
  zero_mem' := by intro j _; funext b; simp [moment]
  smul_mem' := by
    intro c p hp j hj
    funext b
    have H := congrFun (hp j hj) b
    simp only [moment,Pi.zero_apply] at H
    simp [moment,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,H]

theorem allMomentKernel_mem (hm : 0 < m) (p : G m → ℝ) (k : ℕ) :
    p ∈ allMomentKernel m k ↔ ∀ a, (degreeSupport a).card ≤ k → hat p a = 0 := by
  have hz (j : ℕ) : moment (0 : G m → ℝ) j = 0 := by ext b; simp [moment]
  simpa only [allMomentKernel,Submodule.mem_mk,Set.mem_setOf_eq,hz,show ∀ a : G m, hat 0 a = 0 from
    fun a => by simp [hat]] using identifiability_all (k := k) hm p 0

def bandInclude (lo hi : ℕ) (q : DegreeBand m lo hi → ℝ) (a : G m) : ℝ :=
  if h : (degreeSupport a).card ∈ Finset.Icc lo hi then q ⟨a,h⟩ else 0

def kernelEquiv (hm : 0 < m) (k : ℕ) : allMomentKernel m k ≃ₗ[ℝ] (DegreeBand m (k+1) m → ℝ) where
  toFun p a := hat p.val a.val
  invFun q := ⟨hatEquiv.symm (bandInclude (k+1) m q), by
    apply (allMomentKernel_mem hm _ k).2
    intro a ha
    change hatEquiv (hatEquiv.symm (bandInclude (k+1) m q)) a = 0
    have h : (degreeSupport a).card ∉ Finset.Icc (k+1) m := by simp; omega
    exact (congrFun (hatEquiv.apply_symm_apply (bandInclude (k+1) m q)) a).trans (dif_neg h)⟩
  left_inv p := by
    apply Subtype.ext
    apply hat_inj
    funext a
    change hatEquiv _ a = hat p.val a
    have H := congrFun (hatEquiv.apply_symm_apply (bandInclude (k+1) m (fun i => hat p.val i.val))) a
    refine H.trans ?_
    by_cases ha : (degreeSupport a).card ∈ Finset.Icc (k+1) m
    · simp [bandInclude,ha]
    · rw [bandInclude,dif_neg ha]
      have hc : (degreeSupport a).card ≤ m := Finset.card_le_univ _ |>.trans (by simp)
      apply ((allMomentKernel_mem hm p.val k).1 p.property a ?_).symm
      simp only [Finset.mem_Icc,not_and] at ha
      omega
  right_inv q := by
    funext a
    have H := congrFun (hatEquiv.apply_symm_apply (bandInclude (k+1) m q)) a.val
    exact H.trans (dif_pos a.property)
  map_add' p q := by ext a; exact congrFun (hatLinear.map_add p.val q.val) a.val
  map_smul' c p := by ext a; exact congrFun (hatLinear.map_smul c p.val) a.val

theorem kernel_dimension (hm : 0 < m) (k : ℕ) :
    Module.finrank ℝ (allMomentKernel m k) = ∑ j ∈ Finset.Icc (k+1) m, m.choose j := by
  rw [(kernelEquiv hm k).finrank_eq, Module.finrank_fintype_fun_eq_card, degree_band_count]

#print axioms degree_band_count
#print axioms allMomentKernel_mem
#print axioms kernel_dimension
end
end TIR3.MetricMoments
