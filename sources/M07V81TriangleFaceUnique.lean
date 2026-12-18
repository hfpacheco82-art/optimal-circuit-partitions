import M07V81TriangleFaceFinal

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72 M06.Bridge
namespace TIR2.V81.Triangle
variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {H : Network V E} (L : Labelling H)

theorem triangle_selector_optimum_is_partition
    (m : C → Patch V) (z : C → ℝ)
    (q : V → ℚ) (hq : ∀ v,0 ≤ q v ∧ q v ≤ 1/6) (hunit : ∑ v,q v=1)
    (hbudget : geomBudget H q) (hu : eligible H Finset.univ)
    (hmin : ∀ c,minimal (trLabel L) (m c)) (hinj : Function.Injective m)
    (hf : SelectorFeasible m z) (hopt : ∑ c,z c = 3 * Fintype.card V+1)
    (part : Option (TrVertex V) ↪ C) (hpart : ∀ a, m (part a) = partitionCols a) :
    (∀ c ∈ Set.range part, z c = 1) ∧ (∀ c ∉ Set.range part, z c = 0) := by
  classical
  letI : Nonempty (TrVertex V) := ⟨(hu.1.choose,0)⟩
  have hh (c : C) (hc : 0<z c) : c ∈ Set.range part := by
    rcases literal_selector_optimal_support L m z q hq hunit hbudget hu hmin hf hopt c hc with ⟨u,hv⟩|hs
    · exact ⟨some u,hinj (by rw [hpart,hv]; rfl)⟩
    · exact ⟨none,hinj (by rw [hpart,hs]; rfl)⟩
  constructor
  · intro c hc
    obtain ⟨a,rfl⟩ := hc
    obtain ⟨p,hp⟩ := owner_every_part a
    have H (j : C) : selected (m j p.1) p.2 = true ↔ p∈pointColumn m j := by simp [pointColumn]
    have hd := hf.2.1 p
    have hmem : p ∈ pointColumn m (part a) := by simp [pointColumn,hpart,partition_owns,hp]
    rw [Finset.sum_eq_single (part a)] at hd
    · simpa [bit,(H _).mpr hmem] using hd
    · intro b _ hba
      by_cases hb : 0 < z b
      · obtain ⟨a',rfl⟩ := hh b hb
        have hN : p ∉ pointColumn m (part a') := by
          intro h
          have HE : owner p = a' := by simpa [pointColumn,hpart,partition_owns] using h
          exact hba (by rw [← HE,hp])
        have hfalse : selected (m (part a') p.1) p.2 = false := by
          cases h : selected (m (part a') p.1) p.2
          · rfl
          · exact (hN ((H _).mp h)).elim
        simp [bit,hfalse]
      · have hb' : z b = 0 := by linarith [hf.1 b]
        simp [hb']
    · simp
  · intro c hc
    by_cases hz : 0 < z c
    · exact (hc (hh c hz)).elim
    · linarith [hf.1 c]

theorem triangle_value_and_unique_selector
    (q : V → ℚ) (hq : ∀ v,0 ≤ q v ∧ q v ≤ 1/6) (hunit : ∑ v,q v=1)
    (hbudget : geomBudget H q) (hu : eligible H Finset.univ) :
    let K := trLabel L
    let sel := fun (z : PhysicalCols K → ℝ) => SelectorFeasible (originalMask K) (z ∘ physicalEquiv K)
    ∃! z : PhysicalCols K → ℝ, sel z ∧
      (∑ c, z c) = 3 * Fintype.card V + 1 ∧
      ∀ w : PhysicalCols K → ℝ, sel w → (∑ c, w c) ≤ ∑ c, z c := by
  let K := trLabel L
  let e := physicalEquiv K
  let m := originalMask K
  obtain ⟨z,hphys,hz,hmax⟩ := triangle_exact_value L q hunit (fun v => (hq v).1) (fun v => (hq v).2) hbudget hu
  have selz : SelectorFeasible m (z ∘ e) :=
    literal_implies_selector ((physical_feasible_iff K z).1 hphys)
  refine ⟨z,⟨selz,hz,hmax⟩,?_⟩
  intro w hw
  change SelectorFeasible m (w ∘ e) ∧ _ at hw
  have aux (U : PhysicalCols K → ℝ) (hU : SelectorFeasible m (U ∘ e))
      (hsum : ∑ c,U c = 3 * Fintype.card V+1) :=
    triangle_selector_optimum_is_partition L m (U ∘ e) q hq hunit hbudget hu
      (fun c => c.property) Subtype.val_injective hU ((e.sum_comp U).trans hsum)
      (buildPartition K (tr_eligible L hu)) (fun _ => rfl)
  have wcan := aux w hw.1 hw.2.1
  have zcan := aux z selz hz
  funext c
  obtain ⟨a,rfl⟩ := e.surjective c
  by_cases ha : a ∈ Set.range (buildPartition K (tr_eligible L hu))
  · exact (wcan.1 a ha).trans (zcan.1 a ha).symm
  · exact (wcan.2 a ha).trans (zcan.2 a ha).symm

theorem triangle_value_and_unique_literal
    (q : V → ℚ) (hq : ∀ v,0 ≤ q v ∧ q v ≤ 1/6) (hunit : ∑ v,q v=1)
    (hbudget : geomBudget H q) (hu : eligible H Finset.univ) :
    let K := trLabel L
    ∃! z : PhysicalCols K → ℝ, PhysicalFeasible K z ∧
      (∑ c, z c) = 3 * Fintype.card V + 1 ∧
      ∀ w : PhysicalCols K → ℝ, PhysicalFeasible K w → (∑ c, w c) ≤ ∑ c, z c := by
  let K := trLabel L
  let sel := fun (z : PhysicalCols K → ℝ) => SelectorFeasible (originalMask K) (z ∘ physicalEquiv K)
  have hsel (U : PhysicalCols K → ℝ) (hU : PhysicalFeasible K U) : sel U :=
    literal_implies_selector ((physical_feasible_iff K U).1 hU)
  obtain ⟨z,hphys,hz,hmax⟩ := triangle_exact_value L q hunit (fun v => (hq v).1) (fun v => (hq v).2) hbudget hu
  obtain ⟨y,hy,hyu⟩ := triangle_value_and_unique_selector L q hq hunit hbudget hu
  refine ⟨z,⟨hphys,hz,fun w hw => hmax w (hsel w hw)⟩,?_⟩
  intro w hw
  have heq : (∑ c,w c) = ∑ c,z c := hw.2.1.trans hz.symm
  have zstar : z=y := hyu z ⟨hsel z hphys,hz,hmax⟩
  have wstar : w=y := hyu w ⟨hsel w hw.1,hw.2.1,
    by intro U hU; rw [heq]; exact hmax U hU⟩
  exact wstar.trans zstar.symm

#print axioms triangle_selector_optimum_is_partition
#print axioms triangle_value_and_unique_selector
#print axioms triangle_value_and_unique_literal
end TIR2.V81.Triangle
