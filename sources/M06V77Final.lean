import M06V77NoTriple
import M06V76Theta
import M06V76SquareFibre
import M06CycleLabelShort
import M06BridgePhysical

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72
namespace M06.V77
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

theorem no_cycle_equilibrium {r : V → ℝ}
    (conn : cutConnected G Finset.univ Finset.univ)
    (hr : ∀ v,0<r v) (cap : ∀ v,r v≤1/6) (total : ∑ v,r v=1)
    (budget : ∀ U,eligible G U → 6≤cost G r U) : ¬ Nonempty (CycleEquilibrium G r) := by
  rintro ⟨C⟩
  have ntri := no_triangle_from_unit_exits G r hr cap total budget C.supports C.sat C.mass C.unit
  have five (S : Finset V) (hs : S∈C.supports) (hp : 0<C.mass S) : S.card=5 := by
    rcases C.short S hs hp with h4 | h5
    · exfalso
      obtain ⟨q,e,qS,ends⟩ := M06.CycleLabel.label_four G S h4 (C.sat S hs).1.2.1 (C.cycleDegree S hs hp)
      exact M06.V76.Square.square_equilibrium_obstruction G C hr budget ntri S q e q.injective qS
        (C.sat S hs) (C.cycleDegree S hs hp) ends
    · exact h5
  have F5 (S : Finset V) (hs : S∈positiveSupports G C) : S.card=5 :=
    five S (mem_positiveSupports G C S |>.mp hs).1 (mem_positiveSupports G C S |>.mp hs).2
  have h30 := pentagons_force_thirty G r C.supports C.sat C.mass C.coverage
    (fun v => (outgoing_partition G r C.supports C.sat C.mass v).symm.trans
      (unit_ports_give_total G C.supports C.mass C.unit v)) total
    (fun S hs hne => five S hs (lt_of_le_of_ne (C.nonnegative S hs) (Ne.symm hne)))
  obtain ⟨S,hS,T,hT,_,trip⟩ := pentagon_equilibrium_forces_triple G C conn hr cap total budget F5
  have sMem := (mem_positiveSupports G C S).mp hS
  have tMem := (mem_positiveSupports G C T).mp hT
  obtain ⟨q,e,qS,ends⟩ := M06.CycleLabel.label_five G S (F5 S hS) (C.sat S sMem.1).1.2.1
    (C.cycleDegree S sMem.1 sMem.2)
  exact M06V76.equilibrium_pentagon_no_triple G conn (by omega) C hr budget S q e ends qS
    (C.sat S sMem.1) (C.cycleDegree S sMem.1 sMem.2) T tMem.1 tMem.2 trip

/-- Rigidity of the extracted tight face, requiring no odd-row assumptions. -/
theorem geometric_rigidity {r : V → ℝ}
    (conn : cutConnected G Finset.univ Finset.univ)
    (hr : ∀ v,0<r v) (cap : ∀ v,r v≤1/6) (total : ∑ v,r v=1)
    (budget : ∀ U,eligible G U → 6≤cost G r U) (D : OptimalData G r)
    (consistent : ∀ v i w j, D.sels v i = D.sels w j →
       (D.localFace v).T i = (D.localFace w).T j) : Canonical G D := by
  by_contra hb
  exact no_cycle_equilibrium G conn hr cap total budget
    (normalized_cycle_eq_of_noncanonical G D hr cap total budget consistent hb)

theorem physical_value_and_unique (L : Labelling G)
    (q : V → ℚ) (hu : eligible G Finset.univ)
    (hr : ∀ v,0<q v) (cap : ∀ v,q v≤1/6)
    (hb : geomBudget G q) (total : ∑ v,q v=1) :
    ∃! z : M06.Bridge.PhysicalCols L → ℝ, M06.Bridge.PhysicalFeasible L z ∧
      (∑ c, z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : M06.Bridge.PhysicalCols L → ℝ, M06.Bridge.PhysicalFeasible L w → (∑ c,w c) ≤ ∑ c,z c := by
  apply M06.Bridge.physical_value_unique_of_geometry L q hu (fun v => ⟨(hr v).le,cap v⟩) hb total
  have conn : cutConnected G Finset.univ Finset.univ := by
    have hh := hu.2.1
    have heq : inside G (Finset.univ : Finset V) = Finset.univ := by
      ext e
      simp [inside,G.loopless]
    rwa [heq] at hh
  have hr' : ∀ v, 0 < (q v : ℝ) := fun v => by exact_mod_cast hr v
  have cap' : ∀ v, (q v : ℝ) ≤ 1/6 := fun v => by simpa using (Rat.cast_le (K := ℝ)).mpr (cap v)
  have total' : ∑ v,(q v : ℝ)=1 := by exact_mod_cast total
  exact geometric_rigidity G conn hr' cap' total' (M06.Bridge.real_geom_budget q hb)
end M06.V77
