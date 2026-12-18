import TIR3ActiveMass
import TIR3AuxiliaryTightness

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass

namespace TIR3.PhysicalTightness

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}

theorem transport_physical (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (e : E) (s t : V) (st : s ≠ t) (he : G.ends e = {s,t})
    (ell : Labels G s t e) (o : BipolarData (incidence ell st he))
    (hl : o.minorityDown s = true) (hr : o.minorityDown t = false)
    (hne : ∀ i, (C i).Nonempty)
    (closed : ∀ i f, ∑ p ∈ C i, signature L p f = 0)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v f, f ∈ ports G v → 1 ≤ mass L C z v f)
    (htight : mass L C z s e = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1) :
    (∀ v, mass L C z v (ell.edge v 0).val = 1) ∧
    (∀ i, 0 < z i →
      (∑ v, (price (maskSubset (relabel L (toLabelling ell) (C i)) v) : ℝ)) =
        4 - 4 * active L s e (C i)) := by
  classical
  let L' := toLabelling ell
  let C' (i : I) := relabel L L' (C i)
  have nonempty (i : I) : (C' i).Nonempty := (hne i).map
  have rel (i : I) (f : E) : ∑ p ∈ C' i, signature L' p f = 0 :=
    (relabel_closed L L' (C i) f).trans (closed i f)
  have cov := relabel_coverage L L' C z hcov
  have H (v : V) : (∑ i, z i * (flag (maskSubset (C' i) v) 0 : ℝ)) =
      mass L C z v (ell.edge v 0).val := by
    simp_rw [flag_active v e s t ell, ← relabel_mass L L' C z]
    rfl
  have hleft := H s
  rw [ell.port_left] at hleft
  obtain ⟨eqv,eqi⟩ := TIR3.AuxiliaryTightness.transport ell st he o hl hr C' z nonempty rel hz cov
    (fun v => (H v).symm ▸ hodd v _ (ell.edge v 0).property) (hleft.trans htight) opt
  refine ⟨fun v => (H v).symm.trans (eqv v),fun i hi => (eqi i hi).trans ?_⟩
  rw [flag_active s e s t ell]
  rw [ell.port_left]
  unfold active
  rw [show (∑ p ∈ C' i, halfSig L' s e p) = ∑ p ∈ C i, halfSig L s e p
    from relabel_half L L' s e (C i)]

end TIR3.PhysicalTightness

#print axioms TIR3.PhysicalTightness.transport_physical
