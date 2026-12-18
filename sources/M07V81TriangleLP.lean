import M07V81TrianglePrice
import M07V81TriangleConnected
import M06BridgePhysical

namespace TIR2.V81.Triangle
open TIR2.V57.Geometry TIR2.Amigo05.V70
open scoped BigOperators
noncomputable section

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {H : Network V E} (L : Labelling H)

def SelectorFeasible (m : C → Patch V) (z : C → ℝ) : Prop :=
  (∀ c, 0 ≤ z c) ∧
  (∀ p : TrVertex V × Fin 4, (∑ c, z c * bit (selected (m c p.1) p.2)) = 1) ∧
  ∀ u i, 1 ≤ M06.Bridge.flagMass m z u i

theorem literal_implies_selector {m : C → Patch V} {z : C → ℝ} (h : LPFeasible m z) :
    SelectorFeasible m z := by
  refine ⟨h.1,fun p => ?_,M06.Bridge.flagMass_ge_one m z h⟩
  simpa only [bit,pointColumn,Finset.mem_filter,Finset.mem_univ,true_and] using h.2.1 p

def flagSlack (r : ℝ) (m : C → Patch V) (z : C → ℝ) (u : TrVertex V) :=
  wc r * (M06.Bridge.flagMass m z u 0 - 1) +
    wt r * (M06.Bridge.flagMass m z u 1 - 1) +
    wt r * (M06.Bridge.flagMass m z u 2 - 1)

theorem weighted_vertex_sum (m : C → Patch V) (z : C → ℝ)
    (hs : SelectorFeasible m z) (u : TrVertex V) (r : ℝ) :
    flagSlack r m z u + (∑ c, z c * localPrice r (m c u)) = 1+r := by
  have point (j : Fin 4) := hs.2.1 (u,j)
  have fcast (b : Bool) : (b.toNat:ℝ) = bit b := by cases b <;> simp [bit]
  have flagsum (j : Fin 3) : M06.Bridge.flagMass m z u j =
      ∑ c, z c * bit (flagAt (m c u) j) := by
    unfold M06.Bridge.flagMass
    simp only [fcast]
  have D0 := point 0
  have D1 := point 1
  have D2 := point 2
  have D3 := point 3
  simp [selected] at D0 D1 D2 D3
  have Df0 : M06.Bridge.flagMass m z u 0 = ∑ c, z c * bit (flags (m c u)).1 :=
    flagsum 0
  have Df1 : M06.Bridge.flagMass m z u 1 = ∑ c, z c * bit (flags (m c u)).2.1 :=
    flagsum 1
  have Df2 : M06.Bridge.flagMass m z u 2 = ∑ c, z c * bit (flags (m c u)).2.2 :=
    flagsum 2
  simp only [flagSlack,Df0,Df1,Df2,localPrice]
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (z _) (A r),mul_left_comm (z _) (B r),
    mul_left_comm (z _) (P r),mul_left_comm (z _) (wc r),mul_left_comm (z _) (wt r),
    ← Finset.mul_sum,D0,D1,D2,D3]
  unfold A B P wc wt
  ring

theorem literal_duality_gap (m : C → Patch V) (z : C → ℝ) (hz : SelectorFeasible m z)
    (q : V → ℚ) (hq : ∑ v, q v = 1) :
    3 * Fintype.card V + 1 - ∑ c, z c =
      (∑ u : TrVertex V, flagSlack ((q u.1:ℝ)/3) m z u) +
        ∑ c, z c * (trPrice q (m c) - 1) := by
  have H (u : TrVertex V) := weighted_vertex_sum m z hz u ((q u.1:ℝ)/3)
  have S := congrArg (fun f : TrVertex V → ℝ => ∑ u, f u) (funext H)
  dsimp only at S
  rw [Finset.sum_add_distrib] at S
  have rsum : (∑ u : TrVertex V, (q u.1:ℝ)/3) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have Q : ∑ v, (q v:ℝ) = 1 := by exact_mod_cast hq
    calc
      _ = ∑ v, (q v:ℝ) := Finset.sum_congr rfl fun v _ => by ring
      _ = 1 := Q
  rw [Finset.sum_add_distrib,rsum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,trVert_count] at S
  rw [Finset.sum_comm] at S
  simp_rw [← Finset.mul_sum,← trPrice_eq_sum] at S
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
  push_cast at S
  linarith

set_option maxHeartbeats 1500000 in
theorem literal_selector_upper_and_tight (m : C → Patch V) (z : C → ℝ)
    (hz : SelectorFeasible m z) (q : V → ℚ) (hq : ∑ v, q v = 1)
    (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1/6) (hb : geomBudget H q)
    (hm : ∀ c, minimal (trLabel L) (m c)) :
    (∑ c, z c) ≤ 3 * Fintype.card V + 1 ∧
    ((∑ c, z c) = 3 * Fintype.card V + 1 →
      (∀ u i, M06.Bridge.flagMass m z u i = 1) ∧
      ∀ c, 0 < z c → trPrice q (m c) = 1) := by
  have hp (c : C) := trPrice_all L (m c) (hm c).1 (hm c).2.1 q h0 h1 hb
  have hc (c : C) : 0 ≤ z c * (trPrice q (m c) - 1) :=
    mul_nonneg (hz.1 c) (sub_nonneg.mpr (hp c))
  have hm' (u : TrVertex V) : 0 < wc ((q u.1:ℝ)/3) ∧ 0 < wt ((q u.1:ℝ)/3) := by
    have hu : (q u.1:ℝ) ≤ ((1/6:ℚ):ℝ) := (Rat.cast_le (K := ℝ)).mpr (h1 u.1)
    push_cast at hu
    exact (dual_normalization _ (by linarith)).2.2
  have H₀ (u : TrVertex V) := mul_nonneg (hm' u).1.le (sub_nonneg.mpr (hz.2.2 u 0))
  have H₁ (u : TrVertex V) := mul_nonneg (hm' u).2.le (sub_nonneg.mpr (hz.2.2 u 1))
  have H₂ (u : TrVertex V) := mul_nonneg (hm' u).2.le (sub_nonneg.mpr (hz.2.2 u 2))
  have hv (u : TrVertex V) : 0 ≤ flagSlack ((q u.1:ℝ)/3) m z u :=
    add_nonneg (add_nonneg (H₀ u) (H₁ u)) (H₂ u)
  have g := literal_duality_gap m z hz q hq
  have c0 := Finset.sum_nonneg (s := Finset.univ) (fun c _ => hc c)
  have v0 := Finset.sum_nonneg (s := Finset.univ) (fun u _ => hv u)
  refine ⟨by linarith, fun he => ⟨?_,?_⟩⟩
  · intro u i
    have hu := Finset.single_le_sum (f:=fun u => flagSlack ((q u.1:ℝ)/3) m z u)
      (fun u _ => hv u) (Finset.mem_univ u)
    have hZ : flagSlack ((q u.1:ℝ)/3) m z u = 0 := by linarith [hv u]
    have h'0 : wc ((q u.1:ℝ)/3) * (M06.Bridge.flagMass m z u 0 - 1) = 0 := by
      unfold flagSlack at hZ
      linarith [H₀ u,H₁ u,H₂ u]
    have h'1 : wt ((q u.1:ℝ)/3) * (M06.Bridge.flagMass m z u 1 - 1) = 0 := by
      unfold flagSlack at hZ
      linarith [H₀ u,H₁ u,H₂ u]
    have h'2 : wt ((q u.1:ℝ)/3) * (M06.Bridge.flagMass m z u 2 - 1) = 0 := by
      unfold flagSlack at hZ
      linarith [H₀ u,H₁ u,H₂ u]
    fin_cases i
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h'0).resolve_left (hm' u).1.ne')
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h'1).resolve_left (hm' u).2.ne')
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h'2).resolve_left (hm' u).2.ne')
  · intro c hzc
    have Hc := Finset.single_le_sum (f:=fun c => z c * (trPrice q (m c) - 1))
      (fun c _ => hc c) (Finset.mem_univ c)
    dsimp only at Hc
    have hZ : z c * (trPrice q (m c) - 1) = 0 := by linarith [hc c]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZ).resolve_left hzc.ne')

set_option maxHeartbeats 900000 in
/-- The same witness attains the upper bound in the literal LP and in its
selector relaxation, on the full physical circuit universe. -/
theorem triangle_exact_value (q : V → ℚ) (hq : ∑ v, q v = 1)
    (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1/6) (hb : geomBudget H q)
    (hu : M05.Core.eligible H Finset.univ) :
    let K := trLabel L
    ∃ z : M06.Bridge.PhysicalCols K → ℝ, M06.Bridge.PhysicalFeasible K z ∧
      (∑ c, z c) = 3 * Fintype.card V + 1 ∧
      ∀ w : M06.Bridge.PhysicalCols K → ℝ,
        SelectorFeasible (M06.Bridge.originalMask K) (w ∘ M06.Bridge.physicalEquiv K) →
        (∑ c, w c) ≤ ∑ c, z c := by
  let K := trLabel L
  let e := M06.Bridge.physicalEquiv K
  let m := M06.Bridge.originalMask K
  obtain ⟨z,hz,hval⟩ := partition_lower_actual m (M06.Bridge.buildPartition K (tr_eligible L hu))
    (fun _ => rfl)
  let zp := z ∘ e.symm
  have hh : zp ∘ e = z := by funext c; simp [zp]
  have zsum : (∑ c, zp c) = (∑ c, z c) := by
    rw [← e.sum_comp zp]
    apply Finset.sum_congr rfl
    intro c _
    exact congrFun hh c
  refine ⟨zp, (M06.Bridge.physical_feasible_iff K zp).2 (hh.symm ▸ hz),?_,?_⟩
  · rw [zsum,hval,trVert_count]
    push_cast
    ring
  · intro w hw
    rw [zsum,hval,trVert_count,← e.sum_comp w]
    push_cast
    exact (literal_selector_upper_and_tight L m _ hw q hq h0 h1 hb (fun c => c.property)).1

#print axioms triangle_exact_value
#print axioms literal_duality_gap
#print axioms literal_selector_upper_and_tight

end
end TIR2.V81.Triangle
