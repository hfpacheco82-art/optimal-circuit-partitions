import M05V70Integrated
import M05V72Core

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core

namespace M06.Bridge

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {G : Network V E} (L : Labelling G)

theorem real_geom_budget (q : V → ℚ) (hb : geomBudget G q) :
    ∀ S, eligible G S → 6 ≤ cost G (fun v => (q v : ℝ)) S := by
  intro S h
  have H := hb S h.1 h.2.1 h.2.2
  have H' : (1:ℝ) ≤ (∑ v ∈ S, (q v:ℝ)) + ((cut G S).card:ℝ)/6 := by
    have hcast : ((1 : ℚ):ℝ) ≤ (((∑ v ∈ S, q v) + ((cut G S).card:ℚ)/6 : ℚ):ℝ) := Rat.cast_le.mpr H
    push_cast at hcast
    exact hcast
  unfold cost
  linarith

noncomputable def flagMass (m : C → V → Mask) (z : C → ℝ) (v : V) (i : Fin 3) : ℝ :=
  ∑ c, z c * ((flagAt (m c v) i).toNat:ℝ)

theorem flagMass_ge_one (m : C → V → Mask) (z : C → ℝ) (hz : LPFeasible m z) (v : V) (i : Fin 3) :
    1 ≤ flagMass m z v i := by
  have h := hz.2.2 (starCornerRow v i) (starCornerRow_odd v i)
  simp only [column_row_intersect m, row_flag] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro c hc
  cases h' : flagAt (m c v) i <;> simp [h']

theorem parityMass_eq_sum (m : C → V → Mask) (z : C → ℝ) (v : V) :
    RealLP.parityMass m z v = ∑ i, flagMass m z v i := by
  unfold RealLP.parityMass flagMass
  simp_rw [row_count]
  push_cast
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Complementarity at a positive unit budget, including the case where
the permitted multiplier at an individual port is zero. -/
theorem literal_complementarity (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hf : LPFeasible m z)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q)
    (hunit : (∑ v,q v) = 1) (hopt : (∑ c,z c) = (Fintype.card V:ℝ) + 1) :
    (∀ v i, RealLP.oddMult (q v:ℝ) * (flagMass m z v i - 1) = 0) ∧
    (∀ c, 0 < z c → TIR2.Amigo05.V70.columnPrice m q c = 1) := by
  classical
  let r : V → ℝ := fun v => (q v:ℝ)
  have hr v : r v ≤ 1/6 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (hq v).2
    push_cast at hh
    exact hh
  have hm v : 0 ≤ RealLP.oddMult (r v) := RealLP.odd_mult_nonnegative _ (hr v)
  have hsum : (∑ v, r v)=1 := by dsimp [r]; exact_mod_cast hunit
  have ht := RealLP.dual_identity m z r hf.aggregate.1 hf.aggregate.2
  rw [hsum,hopt,sub_self] at ht
  have hpar (v : V) : 3 ≤ RealLP.parityMass m z v := RealLP.real_flag_mass_of_odd_rows m z hf.2.2 v
  have ha (v : V) (_ : v ∈ (Finset.univ : Finset V)) :
      0 ≤ RealLP.oddMult (r v) * (RealLP.parityMass m z v - 3) := mul_nonneg (hm v) (sub_nonneg.mpr (hpar v))
  have hc (c : C) : 1 ≤ RealLP.columnPrice m r c := by
    dsimp [r]
    rw [RealLP.rational_to_real]
    exact_mod_cast min_column_price L q (fun v => (hq v).1) hb (m c) (hmin c)
  have hz (c : C) (_ : c ∈ (Finset.univ : Finset C)) :
      0 ≤ z c * (RealLP.columnPrice m r c - 1) := mul_nonneg (hf.1 c) (sub_nonneg.mpr (hc c))
  have hA := Finset.sum_nonneg ha
  have hZ := Finset.sum_nonneg hz
  constructor
  · intro v i
    have H := Finset.single_le_sum ha (Finset.mem_univ v)
    have h₀ : RealLP.oddMult (r v) * (RealLP.parityMass m z v - 3) = 0 := by
      linarith [ha v (Finset.mem_univ v)]
    by_cases h' : RealLP.oddMult (r v) = 0
    · simp [← show r v = (q v:ℝ) from rfl,h']
    · have hP := (mul_eq_zero.mp h₀).resolve_left h'
      rw [parityMass_eq_sum,Fin.sum_univ_three] at hP
      have hF (j : Fin 3) := flagMass_ge_one m z hf v j
      have hfi : flagMass m z v i = 1 := by
        have h0 := hF 0 ; have h1 := hF 1 ; have h2 := hF 2
        fin_cases i
        · change flagMass m z v 0 = 1; linarith
        · change flagMass m z v 1 = 1; linarith
        · change flagMass m z v 2 = 1; linarith
      simp [hfi]
  · intro c hpos
    have H := Finset.single_le_sum hz (Finset.mem_univ c)
    have h₀ : z c * (RealLP.columnPrice m r c - 1) = 0 := by
      linarith [hz c (Finset.mem_univ c)]
    have h' := (mul_eq_zero.mp h₀).resolve_left hpos.ne'
    have h'' : RealLP.columnPrice m r c = 1 := by linarith
    dsimp [r] at h''
    rw [RealLP.rational_to_real] at h''
    exact_mod_cast h''

end M06.Bridge
