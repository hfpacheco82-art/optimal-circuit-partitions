import M07V78Cut
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace M07.V78.Rational

/-- Finite closed linear inequalities with rational coefficients have a
rational solution whenever they have a real one. Eliminate one coordinate
with Fourier–Motzkin, retaining zero-coefficient rows. -/
theorem point (n : ℕ) {I : Type} [Fintype I] (A : I → Fin n → ℚ) (b : I → ℚ)
    (x : Fin n → ℝ) (hx : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    ∃ y : Fin n → ℚ, ∀ i, ∑ j, A i j * y j ≤ b i := by
  classical
  induction n generalizing I with
  | zero =>
    refine ⟨fun j => Fin.elim0 j,fun i => ?_⟩
    have H := hx i
    simp only [Finset.univ_eq_empty,Finset.sum_empty] at H ⊢
    exact_mod_cast H
  | succ n ih =>
    let c (i : I) := A i 0
    let B (i : I) (j : Fin n) := A i j.succ
    let u (j : Fin n) := x j.succ
    have H (i : I) : (c i : ℝ) * x 0 + (∑ j, (B i j : ℝ) * u j) ≤ (b i : ℝ) := by
      simpa only [Fin.sum_univ_succ,c,B,u] using hx i
    let AP : I ⊕ (I × I) → Fin n → ℚ := fun a k => match a with
      | .inl i => if c i = 0 then B i k else 0
      | .inr (i,j) => if c i < 0 ∧ 0 < c j then c j * B i k - c i * B j k else 0
    let bp : I ⊕ (I × I) → ℚ := fun a => match a with
      | .inl i => if c i = 0 then b i else 0
      | .inr (i,j) => if c i < 0 ∧ 0 < c j then c j * b i - c i * b j else 0
    have HP : ∀ i, ∑ k, (AP i k : ℝ) * u k ≤ (bp i : ℝ) := by
      intro i
      rcases i with i|⟨i,j⟩
      · by_cases hi : c i = 0
        · simpa [AP,bp,hi] using H i
        · simp [AP,bp,hi]
      · by_cases h : c i < 0 ∧ 0 < c j
        · have hi : (c i : ℝ) ≤ 0 := by exact_mod_cast h.1.le
          have hj : (0 : ℝ) ≤ c j := by exact_mod_cast h.2.le
          have hi' := mul_le_mul_of_nonneg_left (H i) hj
          have hj' := mul_le_mul_of_nonpos_left (H j) hi
          simp only [AP,bp,h.1,h.2,and_self,if_true,Rat.cast_sub,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib,
            mul_assoc,← Finset.mul_sum]
          nlinarith
        · simp [AP,bp,h]
    obtain ⟨y,hy⟩ := ih AP bp u HP
    let v (i : I) : ℚ := b i - ∑ j, B i j * y j
    let bd (i : I) : ℚ := v i / c i
    let lower := (Finset.univ : Finset I).filter (fun i => c i < 0)
    let upper := (Finset.univ : Finset I).filter (fun i => 0 < c i)
    have hbd (i j : I) (hi : c i < 0) (hj : 0 < c j) : bd i ≤ bd j := by
      have hh := hy (.inr (i,j))
      simp only [AP,bp,hi,hj,and_self,if_true,sub_mul,Finset.sum_sub_distrib,
        mul_assoc,← Finset.mul_sum] at hh
      change v i / c i ≤ v j / c j
      apply (le_div_iff₀ hj).2
      have H' : c i * v j ≤ v i * c j := by dsimp [v]; nlinarith
      have hc := (div_mul_cancel₀ (v i) (ne_of_lt hi))
      apply (mul_le_mul_left (show 0 < -c i by linarith)).mp
      nlinarith [congrArg (fun w : ℚ => w * c j) hc]
    have zExists : ∃ z : ℚ, (∀ i ∈ lower, bd i ≤ z) ∧ (∀ j ∈ upper, z ≤ bd j) := by
      by_cases hl : lower.Nonempty
      · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image lower bd hl
        refine ⟨bd i,fun k hk => hmax k hk,fun j hj => ?_⟩
        exact hbd i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      · have hv : ∀ i ∈ lower, False := fun i hi => hl ⟨i,hi⟩
        by_cases hu : upper.Nonempty
        · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image upper bd hu
          exact ⟨bd j,fun k hk => (hv k hk).elim,fun k hk => hmin k hk⟩
        · exact ⟨0,fun k hk => (hv k hk).elim,fun k hk => (hu ⟨k,hk⟩).elim⟩
    obtain ⟨z,hl,hu⟩ := zExists
    refine ⟨Fin.cases z y,fun i => ?_⟩
    have h0 : c i * z ≤ v i := by
      rcases lt_trichotomy (c i) 0 with hn|hz|hp
      · have h := hl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
        have hh := mul_le_mul_of_nonpos_left h hn.le
        have he : c i * bd i = v i := by dsimp [bd]; rw [mul_comm,div_mul_cancel₀ _ (ne_of_lt hn)]
        rwa [he] at hh
      · have h := hy (.inl i)
        simp only [AP,bp,hz,if_true] at h
        rw [hz,zero_mul]
        exact sub_nonneg.mpr h
      · have h := hu i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
        exact (mul_comm z (c i)) ▸ (le_div_iff₀ hp).1 h
    simpa [Fin.sum_univ_succ,c,B,v] using (le_sub_iff_add_le.mp h0)

end M07.V78.Rational
#print axioms M07.V78.Rational.point

open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M07.V78.Rational
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem point_fintype {I : Type} [Fintype I] (A : I → V → ℚ) (b : I → ℚ)
    (x : V → ℝ) (hx : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    ∃ y : V → ℚ, ∀ i, ∑ j, A i j * y j ≤ b i := by
  let e := Fintype.equivFin V
  have he (i : I) := e.symm.sum_comp (fun j => (A i j : ℝ) * x j)
  obtain ⟨y,hy⟩ := point (Fintype.card V) (fun i j => A i (e.symm j)) b
    (fun j => x (e.symm j)) (fun i => (he i).symm ▸ hx i)
  refine ⟨fun j => y (e j),fun i => ?_⟩
  have h := e.symm.sum_comp (fun j => A i j * y (e j))
  rw [← h]
  simpa only [e.apply_symm_apply] using hy i

/-- All the closed rational-coefficient unit-budget constraints are
preserved, including faces with zero or maximal coordinates. -/
theorem budget_witness (G : Network V E) (r : V → ℝ)
    (hr : ∀ v, 0 ≤ r v ∧ r v ≤ 1/6) (ht : ∑ v,r v = 1)
    (hb : ∀ S, eligible G S → 6 ≤ cost G r S) :
    ∃ q : V → ℚ, (∀ v, 0 ≤ q v ∧ q v ≤ 1/6) ∧ (∑ v,q v) = 1 ∧
      TIR2.Amigo05.V70.geomBudget G q := by
  classical
  letI : Fintype {S : Finset V // eligible G S} := Fintype.ofFinite _
  let I := Unit ⊕ (Unit ⊕ (V ⊕ (V ⊕ {S : Finset V // eligible G S})))
  letI : Fintype I := inferInstanceAs (Fintype (Unit ⊕ (Unit ⊕ (V ⊕ (V ⊕ {S : Finset V // eligible G S})))))
  let A (i : I) (v : V) : ℚ := match i with
    | .inl _ => 1
    | .inr (.inl _) => -1
    | .inr (.inr (.inl w)) => if v = w then -1 else 0
    | .inr (.inr (.inr (.inl w))) => if v = w then 1 else 0
    | .inr (.inr (.inr (.inr S))) => if v ∈ S.1 then -6 else 0
  let b (i : I) : ℚ := match i with
    | .inl _ => 1
    | .inr (.inl _) => -1
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (.inl _))) => 1/6
    | .inr (.inr (.inr (.inr S))) => (cut G S.1).card - 6
  have HA : ∀ i, ∑ v, (A i v : ℝ) * r v ≤ (b i : ℝ) := by
    rintro (i | i | w | w | ⟨S,hS⟩)
    · simp [A,b,ht]
    · simp [A,b,ht]
    · simpa [A,b,apply_ite,mul_ite,ite_mul] using (hr w).1
    · simpa [A,b,apply_ite,mul_ite,ite_mul] using (hr w).2
    · have h := hb S hS
      unfold cost at h
      simp only [A,b,Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofNat,apply_ite,Rat.cast_neg,Rat.cast_zero,
        ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum]
      linarith
  obtain ⟨q,hq⟩ := point_fintype A b r HA
  refine ⟨q,fun w => ⟨?_,?_⟩,le_antisymm ?_ ?_,?_⟩
  · have H := hq (.inr (.inr (.inl w)))
    simpa [A,b,ite_mul] using H
  · have H := hq (.inr (.inr (.inr (.inl w))))
    simpa [A,b,ite_mul] using H
  · simpa [A,b] using hq (.inl ())
  · simpa [A,b] using hq (.inr (.inl ()))
  · intro S hN hC hD
    have H := hq (.inr (.inr (.inr (.inr ⟨S, hN,hC,hD⟩))))
    simp only [A,b,ite_mul,zero_mul,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum] at H
    linarith

end M07.V78.Rational
#print axioms M07.V78.Rational.point_fintype
#print axioms M07.V78.Rational.budget_witness
