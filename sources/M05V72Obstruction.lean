import M05V72TriangleBridge

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M05.V72

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E) {r : V → ℝ} (D : OptimalData G r)

/-- A necessary obstruction for a counterexample, not a sufficient one.
Every incidence must be crossed outwards by a positive saturated support. -/
theorem noncanonical_obstruction (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : 6 < Fintype.card V) (hne : ¬ Canonical G D) :
    (¬ ∃ S : Finset V, S.card = 3 ∧ (inside G S).card = 3) ∧
    ∃ v0, 0 < delta (D.localFace v0) ∧
      ∀ v i, ∃ S ∈ D.fam, S ≠ Finset.univ ∧ 0 < D.x S ∧ v ∈ S ∧ D.sels v i ∈ cut G S := by
  constructor
  · rintro ⟨S,hs,he⟩
    exact hne (canonical_if_triangle_of_network G D hr cap total budget S hs he)
  · obtain ⟨v,hv⟩ := exists_interior cap total hn
    have hex := interior_excess (D.localFace v) (r v) (D.comp v) hv 0
    have hnon := delta_nonneg_of_zero_excess (D.localFace v) 0 hex
    have hneq : delta (D.localFace v) ≠ 0 :=
      fun h => hne (canonical_of_delta_zero G D hr cap total budget v h)
    have hpos := lt_of_le_of_ne hnon (Ne.symm hneq)
    exact ⟨v,hpos,positive_delta_forces_two_sided_coverage G D v hpos⟩

end M05.V72
