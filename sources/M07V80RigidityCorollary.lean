import M07V80RigidityFinal

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M06.V77
namespace M07.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

/-- The v80.4 counting bound does not require the n≥6 bound needed when
eliminating negative δ. In particular it applies at n=4 as well. -/
theorem support_mass_bound_nonempty [Nonempty V] (h3 : TIR2.V80.Cut3 G)
    (F : Finset (Finset V)) (m : Finset V → ℝ)
    (hF : ∀ S∈F, eligible G S) (hm : ∀ S∈F, 0 ≤ m S) (k : ℝ)
    (hk : ∀ v, cover F m v = k)
    (unit : ∀ v e, e∈ports G v → outgoing G F m v e = 1) :
    (∑ S ∈ F,m S) ≤ k + (Fintype.card V : ℝ)/2 - 1 := by
  classical
  let v : V := Classical.choice inferInstance
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [show (ports G v).card=3 from G.cubic v]; decide :
    0 < (ports G v).card)
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp (G.loopless e)
  obtain ⟨f,s,⟨o⟩⟩ := TIR2.V80.terminal_bipolar G h3 hab he
  let W := TIR2.V80.W G f
  have hb (v : V) (hv : v ∈ W) : (TIR2.V80.earlier G f v).Nonempty :=
    Finset.card_pos.mp (by have := (Finset.mem_filter.mp hv).2; omega)
  let prev (v : V) := if hv : v ∈ W then (hb v hv).choose else e
  have hp (v : V) (hv : v ∈ W) : prev v ∈ TIR2.V80.earlier G f v := by
    rw [show prev v=(hb v hv).choose by simp [prev,hv]]
    exact (hb v hv).choose_spec
  have hport v hv : prev v ∈ ports G v := TIR2.V80.earlier_sub G f v (hp v hv)
  let B (S : Finset V) : ℝ := (if s ∈ S then 1 else 0) +
      ((W.filter (fun v => v ∈ S ∧ prev v ∈ cut G S)).card : ℝ)
  have bone (S : Finset V) (hs : S∈F) : 1 ≤ B S := by
    have H := TIR2.V80.first_attribution G f o prev hp S (hF S hs).1 (hF S hs).2.2
    dsimp [B]
    by_cases hmem : s ∈ S
    · simp [hmem]
    · simp only [hmem,if_false,zero_add] at H ⊢
      exact_mod_cast H
  have ha : (∑ S ∈ F,B S * m S) = cover F m s + ∑ v∈W,outgoing G F m v (prev v) := by
    unfold B cover outgoing
    simp_rw [add_mul,Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro S _
      by_cases h : s ∈ S <;> simp [h]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have hf : W.filter (fun v => v ∈ S ∧ prev v ∉ inside G S) =
          W.filter (fun v => v ∈ S ∧ prev v ∈ cut G S) := by
        ext v
        by_cases hv : v ∈ W
        · by_cases hS : v ∈ S
          · simp [hv,hS,exit_is_a_cut G hS (hport v hv)]
          · simp [hS]
        · simp [hv]
      rw [hf]
  rw [hk,Finset.sum_congr rfl (fun v hv => unit v _ (hport v hv)),
    Finset.sum_const,nsmul_eq_mul,mul_one] at ha
  have hs := Finset.sum_le_sum (s := F) (fun S hS => mul_le_mul_of_nonneg_right (bone S hS) (hm S hS))
  simp only [one_mul] at hs
  have hc : 2 * ((W.card : ℝ) + 1) = (Fintype.card V : ℝ) := by exact_mod_cast TIR2.V80.W_count G o
  linarith

theorem impossible_saturated_balance_nonempty [Nonempty V] (h3 : TIR2.V80.Cut3 G) {r : V → ℝ}
    (F : Finset (Finset V)) (m : Finset V → ℝ)
    (hF : ∀ S∈F, saturated G r S) (hm : ∀ S∈F, 0 ≤ m S) (k : ℝ)
    (hk : ∀ v, cover F m v = k)
    (unit : ∀ v e, e∈ports G v → outgoing G F m v e = 1) (total : ∑ v,r v=1) :
    False := by
  have hu v := (outgoing_partition G r F hF m v).symm.trans (unit_ports_give_total G F m unit v)
  have hlo := saturation_moment G r F hF m k hk hu total
  have hhi := support_mass_bound_nonempty G h3 F m (fun S hS => (hF S hS).1) hm k hk unit
  linarith

#print axioms support_mass_bound_nonempty
#print axioms impossible_saturated_balance_nonempty
end M07.V80
