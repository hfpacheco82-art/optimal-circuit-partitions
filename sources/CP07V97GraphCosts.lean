import CP07V97Spectrum
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace CP07V97
open scoped BigOperators
noncomputable section

/-- An induced leaf interior in a cubic realization: after removing the
duplicated separator endpoints exactly two incident edges were removed,
counted by f. No direct bound on the size of the leaf is assumed. -/
theorem leaf_graph_lower {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (f : V → ℕ) (hdeg : ∀ v, G.degree v + f v = 3)
    (hfringe : ∑ v, f v = 2)
    (E : (∑ v, G.degree v) = 2 * G.edgeFinset.card) :
    4 ≤ Fintype.card V := by
  classical
  have h : (∑ v, (G.degree v + f v)) = ∑ _v : V, 3 :=
    Finset.sum_congr rfl fun v _ => hdeg v
  rw [Finset.sum_add_distrib,E,hfringe] at h
  have hsum : (∑ _v : V, (3 : ℕ)) = 3 * Fintype.card V := by simp [Nat.mul_comm]
  rw [hsum] at h
  apply leaf_interior_ge_four (Fintype.card V) G.edgeFinset.card Fintype.card_pos
    h.symm
  intro hcard
  simpa [hcard] using G.card_edgeFinset_le_card_choose_two

/-- Once port-pairs and the four fresh interior vertices at each leaf are
specified by the vertex decomposition, the count is exact. -/
theorem prescribed_vertex_count {E L V : Type*}
    [Fintype E] [Fintype L] [Fintype V]
    (verts : V ≃ ((E × Fin 2) ⊕ (L × Fin 4))) :
    Fintype.card V = 2*Fintype.card E+4*Fintype.card L := by
  rw [Fintype.card_congr verts]
  simp
  omega

end
end CP07V97
