import V57Boundary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace TIR3.CP14ScanBudget

/-- Each deletion test records the vertices whose adjacency lists were scanned.
The bound counts adjacency entries and assumes lists have length at most three,
each list is scanned at most once per test, and no more than one test per edge.
It does not specify how the connectivity traversal chooses its next vertex. -/
theorem adjacency_reads_le {V E : Type*} [Fintype V] [Fintype E]
    (tests : Finset E) (scanned : E → Finset V) (entries : V → ℕ)
    (degreeLe : ∀ v, entries v ≤ 3)
    (handshake : 2 * Fintype.card E = 3 * Fintype.card V) :
    2 * (∑ e ∈ tests, ∑ v ∈ scanned e, entries v) ≤
      9 * Fintype.card V * Fintype.card V := by
  classical
  have one (e : E) : (∑ v ∈ scanned e, entries v) ≤ 3 * Fintype.card V := by
    calc
      _ ≤ ∑ _v ∈ scanned e, (3 : ℕ) := Finset.sum_le_sum fun v _ => degreeLe v
      _ = (scanned e).card * 3 := by simp
      _ ≤ Fintype.card V * 3 := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
      _ = _ := Nat.mul_comm _ _
  have bound : (∑ e ∈ tests, ∑ v ∈ scanned e, entries v) ≤
      Fintype.card E * (3 * Fintype.card V) := by
    calc
      _ ≤ ∑ _e ∈ tests, (3 * Fintype.card V) := Finset.sum_le_sum fun e _ => one e
      _ = tests.card * (3 * Fintype.card V) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  calc
    _ ≤ 2 * (Fintype.card E * (3 * Fintype.card V)) := Nat.mul_le_mul_left _ bound
    _ = (2 * Fintype.card E) * (3 * Fintype.card V) := (Nat.mul_assoc _ _ _).symm
    _ = _ := by rw [handshake]; ring

open TIR2.V57.Geometry

theorem network_adjacency_reads_le {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Network V E)
    (tests : Finset E) (scanned : E → Finset V) :
    2 * (∑ e ∈ tests, ∑ v ∈ scanned e, (ports G v).card) ≤
      9 * Fintype.card V * Fintype.card V := by
  have H := local_double_count G (Finset.univ : Finset V)
  have hc : cut G (Finset.univ : Finset V) = ∅ := by
    ext e
    simp [cut, G.loopless]
  have hi : inside G (Finset.univ : Finset V) = Finset.univ := by
    ext e
    simp [inside, G.loopless]
  rw [hc, hi, Finset.card_empty, zero_add, Finset.card_univ, Finset.card_univ] at H
  exact adjacency_reads_le tests scanned (fun v => (ports G v).card)
    (fun v => le_of_eq (G.cubic v)) H.symm

end TIR3.CP14ScanBudget

#print axioms TIR3.CP14ScanBudget.adjacency_reads_le

#print axioms TIR3.CP14ScanBudget.network_adjacency_reads_le
