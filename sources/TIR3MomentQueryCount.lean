import TIR3MomentDimension
import TIR3AdaptiveTranscript
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped BigOperators
open TIR2.Walsh
namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {m : ℕ}

def Query (m k : ℕ) := {j : ℕ // j ≤ k} × G m

def momLinear (j : ℕ) (b : G m) : (G m → ℝ) →ₗ[ℝ] ℝ where
  toFun p := moment p j b
  map_add' p q := by simp [moment,add_mul,Finset.sum_add_distrib]
  map_smul' c p := by simp [moment,mul_assoc,← Finset.mul_sum]

def target (m k : ℕ) : (G m → ℝ) →ₗ[ℝ] (DegreeBand m 1 k → ℝ) :=
  LinearMap.pi fun a => (LinearMap.proj a.val).comp hatLinear

def bandLinear (m lo hi : ℕ) : (DegreeBand m lo hi → ℝ) →ₗ[ℝ] (G m → ℝ) where
  toFun := bandInclude lo hi
  map_add' p q := by funext a; by_cases h : (degreeSupport a).card ∈ Finset.Icc lo hi <;> simp [bandInclude,h]
  map_smul' c p := by funext a; by_cases h : (degreeSupport a).card ∈ Finset.Icc lo hi <;> simp [bandInclude,h]

def embed (m k : ℕ) : (DegreeBand m 1 k → ℝ) →ₗ[ℝ] (G m → ℝ) :=
  hatEquiv.symm.toLinearMap.comp (bandLinear m 1 k)

theorem embed_right_inv (v : DegreeBand m 1 k → ℝ) : target m k (embed m k v) = v := by
  funext a
  change hatEquiv (hatEquiv.symm (bandInclude 1 k v)) a.val = v a
  rw [LinearEquiv.apply_symm_apply,bandInclude,dif_pos a.property]
  rfl

theorem degree_zero_iff (a : G m) : (degreeSupport a).card = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext i
    by_contra h'
    have hp : i ∈ degreeSupport a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩
    rw [Finset.card_eq_zero.mp h] at hp
    simpa using hp
  · rintro rfl
    simp [degreeSupport]

theorem hat_zero (p : G m → ℝ) : hat p 0 = ∑ x, p x := by simp [hat,chi,dot,bitSign]

theorem embed_mass_zero (v : DegreeBand m 1 k → ℝ) : ∑ x, embed m k v x = 0 := by
  rw [← hat_zero]
  change hatEquiv (hatEquiv.symm (bandInclude 1 k v)) 0 = 0
  rw [LinearEquiv.apply_symm_apply]
  simp [bandInclude,degreeSupport]

theorem low_target_determines_moment (hm : 0 < m) {p q : G m → ℝ}
    (h0 : ∑ x, p x = ∑ x, q x) (h : target m k p = target m k q) :
    moment p k = moment q k := by
  apply (identifiability_fixed hm p q).2
  intro a ha
  by_cases a0 : a = 0
  · subst a; simpa [hat_zero] using h0
  · have h1 : 1 ≤ (degreeSupport a).card := Nat.pos_of_ne_zero fun H => a0 ((degree_zero_iff a).1 H)
    exact congrFun h ⟨a,Finset.mem_Icc.2 ⟨h1,ha⟩⟩

def uniform (m : ℕ) : G m → ℝ := fun _ => (Fintype.card (G m) : ℝ)⁻¹

theorem uniform_pos (x : G m) : 0 < uniform m x := by unfold uniform; rw [card_G]; positivity

theorem uniform_law (m : ℕ) : IsLaw (uniform m) := by
  refine ⟨fun x => (uniform_pos x).le,?_⟩
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_inv_cancel₀]; rw [card_G]; positivity

theorem moment_query_lower {k n : ℕ} (hn : n < ∑ j ∈ Finset.Icc 1 k, m.choose j)
    (P : Protocol (Query m k) n) :
    ∃ p q : G m → ℝ, IsLaw p ∧ IsLaw q ∧
      P.transcript (fun s => moment p s.1.val s.2) = P.transcript (fun s => moment q s.1.val s.2) ∧
      ∃ a, 1 ≤ (degreeSupport a).card ∧ (degreeSupport a).card ≤ k ∧ hat p a ≠ hat q a := by
  rw [← degree_band_count (m := m)] at hn
  obtain ⟨q,hq,ht,hd⟩ := adaptive_lower_bound hn
    (fun s : Query m k => momLinear s.1.val s.2) (target m k) (embed m k)
    embed_right_inv embed_mass_zero (uniform m) (uniform_law m) uniform_pos P
  refine ⟨uniform m,q,uniform_law m,hq,ht,?_⟩
  have he : ∃ a : DegreeBand m 1 k, hat (uniform m) a.val ≠ hat q a.val := by
    by_contra! H
    exact hd (funext H)
  obtain ⟨a,ha⟩ := he
  exact ⟨a.val,(Finset.mem_Icc.mp a.property).1,(Finset.mem_Icc.mp a.property).2,ha⟩

theorem scalar_rows (A J : Type*) [Fintype A] (r : J → Module.Dual ℝ (A → ℝ))
    (h : ∀ x : A → ℝ, (∀ j, r j x = 0) → x = 0) :
    ∃ s : Fin (Fintype.card A) → J, Function.Injective s ∧
      ∀ x : A → ℝ, (∀ i, r (s i) x = 0) → x = 0 := by
  let W := Submodule.span ℝ (Set.range r)
  have hW : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro d hd
    rw [Submodule.mem_bot]
    exact h d fun j => (Submodule.mem_dualCoannihilator d).mp hd _ (Submodule.subset_span ⟨j,rfl⟩)
  have hdim : Module.finrank ℝ W = Fintype.card A := by
    have H := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rwa [hW,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card] at H
  obtain ⟨F,hF,hspan,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range r)
  let e : Fin (Fintype.card A) ≃ Fin (Module.finrank ℝ W) := finCongr hdim.symm
  choose s hs using hF
  refine ⟨s ∘ e, fun i j hij => ?_, fun x hx => ?_⟩
  · apply e.injective
    exact hind.injective ((hs (e i)).symm.trans ((congrArg r hij).trans (hs (e j))))
  · apply h
    intro j
    have hr : r j ∈ Submodule.span ℝ (Set.range F) := hspan.symm ▸ Submodule.subset_span ⟨j,rfl⟩
    refine Submodule.span_induction (fun _ ⟨i,hi⟩ => ?_) (by simp)
      (fun p q _ _ hp hq => by simp [hp,hq]) (fun c p _ hp => by simp [hp]) hr
    rw [← hi, ← hs i, ← e.apply_symm_apply i]
    exact hx (e.symm i)

theorem moment_query_upper (hm : 0 < m) (k : ℕ) :
    ∃ s : Fin (∑ j ∈ Finset.Icc 1 k, m.choose j) → G m, Function.Injective s ∧
      ∀ p q : G m → ℝ, IsLaw p → IsLaw q →
        (∀ i, moment p k (s i) = moment q k (s i)) →
        ∀ a, (degreeSupport a).card ≤ k → hat p a = hat q a := by
  let r (b : G m) := (momLinear k b).comp (embed m k)
  have hz : ∀ v : DegreeBand m 1 k → ℝ, (∀ b, r b v = 0) → v = 0 := by
    intro v h
    have H : moment (embed m k v) k = moment 0 k := by
      funext b
      simpa [moment, Pi.zero_apply] using h b
    apply funext
    intro a
    have ht := (identifiability_fixed hm _ _).mp H a.val (Finset.mem_Icc.mp a.property).2
    simp only [hat, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at ht
    exact (congrFun (embed_right_inv v) a).symm.trans ht
  rw [← degree_band_count (m := m)]
  obtain ⟨s,hs,hi⟩ := scalar_rows (DegreeBand m 1 k) (G m) r hz
  refine ⟨s,hs,fun p q hp hq h a ha => ?_⟩
  have hmass : ∑ x, (p-q) x = 0 := by simp [Pi.sub_apply,Finset.sum_sub_distrib,hp.2,hq.2]
  let v := target m k (p-q)
  have he : moment (p-q) k = moment (embed m k v) k :=
    low_target_determines_moment hm (hmass.trans (embed_mass_zero v).symm) (embed_right_inv v).symm
  have hv : v = 0 := hi _ fun i => by
    have h' : momLinear k (s i) p = momLinear k (s i) q := h i
    have h'' : momLinear k (s i) (p-q) = 0 := by simp [map_sub,h']
    exact (congrFun he (s i)).symm.trans h''
  by_cases h0 : a = 0
  · subst a; rw [hat_zero,hat_zero,hp.2,hq.2]
  · have hc : 1 ≤ (degreeSupport a).card := Nat.pos_of_ne_zero fun H => h0 ((degree_zero_iff _).mp H)
    have h' := congrFun hv ⟨a,Finset.mem_Icc.2 ⟨hc,ha⟩⟩
    change hatLinear (p-q) a = 0 at h'
    rw [map_sub] at h'
    exact sub_eq_zero.mp h'

#print axioms moment_query_lower
#print axioms moment_query_upper
end
end TIR3.MetricMoments
