import TIR3PhysicalTightness
import AM11V98MetricBridge

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass

namespace TIR3.IncidenceReduced

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}

def row (v : V) (j : Fin 3) : Finset (V × Fin 4) :=
  ((Finset.univ : Finset (Fin 4)).erase (Fin.castAdd 1 j)).map
    ⟨fun i => (v,i),fun _ _ h => congrArg Prod.snd h⟩

theorem row_mem (v : V) (j : Fin 3) (p : V × Fin 4) :
    p ∈ row v j ↔ p.1 = v ∧ p.2.val ≠ j.val := by
  obtain ⟨u,i⟩ := p
  simp only [row,Finset.mem_map,Finset.mem_erase,Finset.mem_univ,and_true,
    Function.Embedding.coeFn_mk,Prod.mk.injEq]
  constructor
  · rintro ⟨k,hn,rfl,rfl⟩
    exact ⟨rfl,fun h => hn (Fin.ext h)⟩
  · rintro ⟨rfl,hn⟩
    exact ⟨i,fun h => hn (congrArg Fin.val h),rfl,rfl⟩

theorem row_three (v : V) (j : Fin 3) : (row v j).card = 3 := by
  simp [row]

theorem half_port (L : Labelling G) (v : V) (j : Fin 3) (p : V × Fin 4) :
    halfSig L v (L.port v j) p = if p ∈ row v j then 1 else 0 := by
  simp only [row_mem]
  by_cases H : p.1 = v
  · rcases p with ⟨u,i⟩
    change u = v at H
    subst u
    have hu : v ∈ G.ends (L.port v j) :=
      (mem_ports G v _).mp (by rw [← L.onboard]; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    simp only [halfSig, signature, hu, if_true, true_and, (L.port v).injective.eq_iff]
    have T : ∀ (i : Fin 4) (j : Fin 3),
        (if i = 3 then (1 : ZMod 2) else
          if (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j then 0 else 1) =
            if i.val ≠ j.val then 1 else 0 := by decide
    exact T i j
  · simp [halfSig,H]

theorem active_is_odd (L : Labelling G) (v : V) (j : Fin 3) (C : Finset (V × Fin 4)) :
    active L v (L.port v j) C = if Odd ((row v j) ∩ C).card then 1 else 0 := by
  unfold active
  simp_rw [half_port]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show C.filter (fun p => p ∈ row v j) = row v j ∩ C from by ext p; simp [and_comm]]
  exact if_congr (_root_.AM11.V98.parity_eq_one _) rfl rfl

theorem reduced_incidence_iff (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ) :
    (∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0)) ↔
      (∀ v e, e ∈ ports G v → 1 ≤ mass L C z v e) := by
  constructor
  · intro h v e he
    obtain ⟨j,rfl⟩ := port_onto L v e he
    simpa only [mass,active_is_odd] using h v j
  · intro h v j
    have hj : L.port v j ∈ ports G v := by
      rw [← L.onboard]
      exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
    simpa only [mass,active_is_odd] using h v (L.port v j) hj

end TIR3.IncidenceReduced

#print axioms TIR3.IncidenceReduced.reduced_incidence_iff
