import M07V78Selectors
import M07V78Rational
import M07V80RigidityFinal

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72 M06.Bridge
namespace M07.V80
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

theorem selector_is_literal_read {C : Type} [Fintype C] (m : C → V → Mask) (z : C → ℝ)
    (v : V) (i : Fin 3) :
    flagMass m z v i =
      ∑ c, z c * (if Odd ((starCornerRow v i) ∩ pointColumn m c).card then 1 else 0) := by
  unfold flagMass
  simp only [column_row_intersect m, row_flag]
  apply Finset.sum_congr rfl
  intro c hc
  cases h : flagAt (m c v) i <;> simp [h]

theorem selector_canonical (q : V → ℚ) (hu : eligible G Finset.univ)
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1/6) (hb : geomBudget G q) (ht : ∑ v,q v = 1)
    (z : FullCols L → ℝ) (hz : M07.V78.Selectors.Feasible (originalMask L) z)
    (hv : (∑ c,z c) = (Fintype.card V : ℝ) + 1) :
    (∀ c ∈ Set.range (buildPartition L hu), z c = 1) ∧
    (∀ c ∉ Set.range (buildPartition L hu), z c = 0) := by
  letI : Nonempty V := ⟨hu.1.choose⟩
  apply M07.V78.Selectors.literal_unique_optimum_of_geometry L (originalMask L) z q
    (fun c => c.property) Subtype.val_injective hz hq hb hu ht hv
    _ (buildPartition L hu) (fun _ => rfl)
  intro D hc
  apply geometric_rigidity G _ _ _ (real_geom_budget q hb) D hc
  · intro v
    exact (Rat.cast_nonneg.mpr (hq v).1)
  · intro v
    simpa using (Rat.cast_le (K := ℝ)).mpr (hq v).2
  · exact_mod_cast ht

theorem selector_value_and_unique (q : V → ℚ)
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1/6) (hb : geomBudget G q) (ht : ∑ v,q v = 1) :
    ∃! z : FullCols L → ℝ, M07.V78.Selectors.Feasible (originalMask L) z ∧
      (∑ c,z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : FullCols L → ℝ, M07.V78.Selectors.Feasible (originalMask L) w → (∑ c,w c) ≤ ∑ c,z c := by
  have hn := budget_card q (fun v => (hq v).2) ht
  have h3 := M07.V78.rational_cut3 G q (fun v => (hq v).1) ht hb
  have hu := cut3_univ_eligible G h3 (by omega)
  obtain ⟨z,hz,hval,hmax⟩ := M07.V78.Selectors.selector_original_value L q hu hq hb ht
  refine ⟨z,⟨hz,hval,hmax⟩,?_⟩
  intro w hw
  have zcan := selector_canonical L q hu hq hb ht z hz hval
  have wcan := selector_canonical L q hu hq hb ht w hw.1 hw.2.1
  funext c
  by_cases hc : c ∈ Set.range (buildPartition L hu)
  · exact (wcan.1 c hc).trans (zcan.1 c hc).symm
  · exact (wcan.2 c hc).trans (zcan.2 c hc).symm

/-- v80.1 with the real geometric hypothesis of the original statement,
not a rational-witness assumption. The literal column set is unchanged. -/
theorem literal_value_and_unique_real (r : V → ℝ)
    (hr : ∀ v,0 ≤ r v ∧ r v ≤ 1/6) (ht : ∑ v,r v = 1)
    (hb : ∀ S,eligible G S → 6 ≤ cost G r S) :
    ∃! z : PhysicalCols L → ℝ, PhysicalFeasible L z ∧
      (∑ c,z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : PhysicalCols L → ℝ, PhysicalFeasible L w → (∑ c,w c) ≤ ∑ c,z c := by
  obtain ⟨q,hq,hqt,hqb⟩ := M07.V78.Rational.budget_witness G r hr ht hb
  exact physical_value_and_unique G L q hq hqb hqt

theorem selector_value_and_unique_real (r : V → ℝ)
    (hr : ∀ v,0 ≤ r v ∧ r v ≤ 1/6) (ht : ∑ v,r v = 1)
    (hb : ∀ S,eligible G S → 6 ≤ cost G r S) :
    ∃! z : FullCols L → ℝ, M07.V78.Selectors.Feasible (originalMask L) z ∧
      (∑ c,z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : FullCols L → ℝ, M07.V78.Selectors.Feasible (originalMask L) w → (∑ c,w c) ≤ ∑ c,z c := by
  obtain ⟨q,hq,hqt,hqb⟩ := M07.V78.Rational.budget_witness G r hr ht hb
  exact selector_value_and_unique L q hq hqb hqt

end M07.V80
#print axioms M07.V80.selector_is_literal_read
#print axioms M07.V80.selector_canonical
#print axioms M07.V80.selector_value_and_unique
#print axioms M07.V80.literal_value_and_unique_real
#print axioms M07.V80.selector_value_and_unique_real
