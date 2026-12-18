import TIR3ActiveSides

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge

namespace TIR3.UnitPorts
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
set_option linter.unusedSectionVars false

theorem unit_index (D : Finset (V × Fin 4)) (u : V)
    (hu : (atVertex D u).Nonempty) (one : (atVertex D u).card ≤ 1) :
    ∃ k : Fin 4, atVertex D u = {(u,k)} := by
  have hc := Finset.card_pos.mpr hu
  obtain ⟨⟨v,k⟩,h⟩ := Finset.card_eq_one.mp (by omega : (atVertex D u).card = 1)
  have H : (v,k) ∈ atVertex D u := by rw [h]; simp
  have hv := (Finset.mem_filter.mp H).2
  exact ⟨k,hv ▸ h⟩

theorem active_at (L : Labelling G) (D : Finset (V × Fin 4)) (u : V) (k : Fin 4)
    (hk : atVertex D u = {(u,k)}) (j : Fin 3) :
    active L u (L.port u j) D = 1 ↔ k = 3 ∨ k.val ≠ j.val := by
  classical
  have hu : u ∈ G.ends (L.port u j) := (mem_ports G u _).mp
    (by rw [← L.onboard]; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have Q : (∑ p ∈ D, halfSig L u (L.port u j) p) = signature L (u,k) (L.port u j) := by
    change (∑ p ∈ D, if p.1 = u then signature L p (L.port u j) else 0) = _
    rw [← Finset.sum_filter]
    change (∑ p ∈ atVertex D u, signature L p (L.port u j)) = _
    rw [hk,Finset.sum_singleton]
  rw [active,Q]
  have z : (0 : ZMod 2) ≠ 1 := by decide
  by_cases hs : k = 3
  · simp [signature,hs,hu]
  · have hlt : k.val < 3 := by
      have nn : k.val ≠ 3 := fun e => hs (Fin.ext e)
      have hh := k.isLt
      omega
    have H : (⟨k.val % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = j ↔ k.val = j.val := by
      rw [Fin.ext_iff]
      change k.val % 3 = j.val ↔ _
      rw [Nat.mod_eq_of_lt hlt]
    have hn : (0 : ℝ) ≠ 1 := by norm_num
    simp only [signature,if_pos hu,if_neg hs,Prod.fst,Prod.snd,(L.port u).injective.eq_iff,H]
    by_cases t : k.val = j.val <;> simp [hs,t,z,hn]

theorem decode (L : Labelling G) (D : Finset (V × Fin 4)) (u : V) (k : Fin 4)
    (hk : atVertex D u = {(u,k)}) (i j l : Fin 3)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (pair : active L u (L.port u i) D = 1) :
    ((active L u (L.port u j) D = 1 ∧ active L u (L.port u l) D = 1) ↔ k = 3) ∧
    (active L u (L.port u j) D ≠ 1 ↔ k = j.castSucc) ∧
    (active L u (L.port u l) D ≠ 1 ↔ k = l.castSucc) := by
  have table : ∀ (k : Fin 4) (i j l : Fin 3), i ≠ j → i ≠ l → j ≠ l →
      (k = 3 ∨ k.val ≠ i.val) →
      (((k = 3 ∨ k.val ≠ j.val) ∧ (k = 3 ∨ k.val ≠ l.val)) ↔ k = 3) ∧
      (¬ (k = 3 ∨ k.val ≠ j.val) ↔ k = j.castSucc) ∧
      (¬ (k = 3 ∨ k.val ≠ l.val) ↔ k = l.castSucc) := by decide
  simpa only [Ne,active_at L D u k hk] using table k i j l ij il jl ((active_at L D u k hk i).mp pair)

end TIR3.UnitPorts

#print axioms TIR3.UnitPorts.decode
