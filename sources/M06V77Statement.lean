import M06V77Final

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72
namespace M06.V77
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

/-- v77.1 itself: arbitrary nonnegative real weights on saturated proper
supports, with a constant coverage k and oriented exit masses equal to one,
are infeasible, before imposing any odd-row constraints. -/
theorem geometric_balance_impossible {r : V → ℝ}
    (conn : cutConnected G Finset.univ Finset.univ)
    (hr : ∀ v,0<r v) (cap : ∀ v,r v≤1/6) (total : ∑ v,r v=1)
    (budget : ∀ U,eligible G U → 6≤cost G r U)
    (F : Finset (Finset V)) (hF : ∀ S∈F, saturated G r S)
    (m : Finset V → ℝ) (hm : ∀ S∈F, 0≤m S) (k : ℝ)
    (hk : ∀ v, cover F m v=k)
    (unit : ∀ v e,e∈ports G v → outgoing G F m v e=1) : False := by
  obtain ⟨k3,hdeg⟩ := no_positive_branch G r hr cap total budget F hF m hm k hk
    (unit_ports_give_total G F m unit)
  have noTri := no_triangle_from_unit_exits G r hr cap total budget F hF m unit
  exact no_cycle_equilibrium G conn hr cap total budget
    ⟨⟨F,m,hF,hm,fun v => (hk v).trans k3,unit,
        fun S hs hp => positive_cycles_short G r hr S (hF S hs) (hdeg S hs hp) noTri,hdeg⟩⟩

/-- Identify the unique optimum with the physically indexed partition:
each corner trio and the global star has mass one, all other columns zero. -/
theorem physical_optimum_is_partition (L : Labelling G)
    (q : V → ℚ) (hu : eligible G Finset.univ)
    (hr : ∀ v,0<q v) (cap : ∀ v,q v≤1/6)
    (hb : geomBudget G q) (total : ∑ v,q v=1)
    (z : M06.Bridge.PhysicalCols L → ℝ) (hz : M06.Bridge.PhysicalFeasible L z)
    (hv : (∑ c, z c) = (Fintype.card V:ℝ) + 1) :
    (∀ a, z (M06.Bridge.physicalEquiv L (M06.Bridge.buildPartition L hu a)) = 1) ∧
    (∀ c, (∀ a, M06.Bridge.physicalEquiv L (M06.Bridge.buildPartition L hu a) ≠ c) → z c = 0) := by
  letI : Nonempty V := Nonempty.intro hu.1.choose
  let e := M06.Bridge.physicalEquiv L
  let part := M06.Bridge.buildPartition L hu
  have H := M06.Bridge.literal_unique_optimum_of_geometry L (M06.Bridge.originalMask L)
    (z ∘ e) q (fun c => c.property) Subtype.val_injective
    ((M06.Bridge.physical_feasible_iff L z).1 hz)
    (fun v => ⟨(hr v).le,cap v⟩) hb hu total ((e.sum_comp z).trans hv) (by
      have conn : cutConnected G Finset.univ Finset.univ := by
        simpa only [allEdgesInside] using hu.2.1
      have rPos : ∀ v, 0 < (q v : ℝ) := fun v => by exact_mod_cast hr v
      have rCap : ∀ v, (q v : ℝ) ≤ 1/6 := fun v => by
        simpa using (Rat.cast_le (K := ℝ)).mpr (cap v)
      have rSum : ∑ v,(q v : ℝ)=1 := by exact_mod_cast total
      exact geometric_rigidity G conn rPos rCap rSum (M06.Bridge.real_geom_budget q hb))
    part (fun _ => rfl)
  constructor
  · intro a
    exact H.1 (part a) ⟨a,rfl⟩
  · intro c hc
    have Hc : e.symm c ∉ Set.range part := by
      rintro ⟨a,ha⟩
      exact hc a ((congrArg e ha).trans (e.apply_symm_apply c))
    simpa [e,Function.comp_def] using H.2 (e.symm c) Hc

end M06.V77
