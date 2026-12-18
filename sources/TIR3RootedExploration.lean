import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Tactic

namespace TIR3.RootedExploration

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

theorem exists_walk_length (hc : G.Connected) (v r : V) :
    ∃ n : ℕ, ∃ p : G.Walk v r, p.length = n := by
  obtain ⟨p⟩ := hc v r
  exact ⟨p.length, p, rfl⟩

noncomputable def depth (hc : G.Connected) (r v : V) : ℕ := by
  classical
  exact Nat.find (exists_walk_length G hc v r)

theorem depth_le_walk (hc : G.Connected) {v r : V} (p : G.Walk v r) :
    depth G hc r v ≤ p.length := by
  classical
  exact Nat.find_min' (exists_walk_length G hc v r) ⟨p, rfl⟩

theorem depth_root (hc : G.Connected) (r : V) : depth G hc r r = 0 :=
  Nat.eq_zero_of_le_zero (depth_le_walk G hc SimpleGraph.Walk.nil)

theorem adjacent_predecessor (hc : G.Connected) {v r : V} (hv : v ≠ r) :
    ∃ u, G.Adj v u ∧ depth G hc r u < depth G hc r v := by
  classical
  obtain ⟨p, hp⟩ := Nat.find_spec (exists_walk_length G hc v r)
  change p.length = depth G hc r v at hp
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ u _ e q =>
    exact ⟨u, e, by
      have h := depth_le_walk G hc q
      simp only [Walk.length_cons] at hp
      omega⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Every finite connected component admits an injectively ordered
exploration rooted at any chosen vertex. Every later vertex has an
earlier neighbour. In particular the root can be of degree two when such
a vertex exists. -/
theorem exists_rooted_exploration (hc : G.Connected) (r : V) :
    ∃ key : V → ℕ, Function.Injective key ∧
      (∀ v, v ≠ r → key r < key v) ∧
      (∀ v, v ≠ r → ∃ u, G.Adj v u ∧ key u < key v) := by
  classical
  let e := Fintype.equivFin V
  let N := Fintype.card V
  let key := fun v => depth G hc r v * N + (e v).val
  have order (u v : V) (h : depth G hc r u < depth G hc r v) :
      key u < key v := by
    have hu : (e u).val < N := (e u).isLt
    have hmul := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hmul
    change depth G hc r u * N + (e u).val <
      depth G hc r v * N + (e v).val
    omega
  refine ⟨key, ?_, ?_, ?_⟩
  · intro a b hab
    have hmod := congrArg (fun x : ℕ => x % N) hab
    change (depth G hc r a * N + (e a).val) % N =
      (depth G hc r b * N + (e b).val) % N at hmod
    simp only [Nat.mul_add_mod_self_right] at hmod
    rw [Nat.mod_eq_of_lt (e a).isLt, Nat.mod_eq_of_lt (e b).isLt] at hmod
    exact e.injective (Fin.ext hmod)
  · intro v hv
    obtain ⟨u, _, hu⟩ := adjacent_predecessor G hc hv
    exact order r v (by rw [depth_root]; omega)
  · intro v hv
    obtain ⟨u, hu, huv⟩ := adjacent_predecessor G hc hv
    exact ⟨u, hu, order u v huv⟩

/-- On four vertices every degree-three vertex other than a given leaf
must be one of the leaf's neighbours; there is at most one. -/
theorem four_vertices_leaf_degree_three
    (r : V) (hn : Fintype.card V = 4) (hr : G.degree r = 1) :
    ((univ : Finset V).filter fun v => G.degree v = 3).card ≤ 1 := by
  have sub : ((univ : Finset V).filter fun v => G.degree v = 3) ⊆
      G.neighborFinset r := by
    intro v hv
    have hd := (mem_filter.mp hv).2
    have hvr : v ≠ r := by intro h; rw [h, hr] at hd; omega
    have hvset : G.neighborFinset v ⊆ (univ : Finset V).erase v := by
      intro w hw
      exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, mem_univ w⟩
    have hveq := eq_of_subset_of_card_le hvset (by
      rw [card_erase_of_mem (mem_univ v), card_univ, G.card_neighborFinset_eq_degree, hn, hd])
    have hrv : r ∈ G.neighborFinset v := by
      rw [hveq]
      exact mem_erase.mpr ⟨hvr.symm, mem_univ r⟩
    exact (G.mem_neighborFinset r v).mpr (G.symm ((G.mem_neighborFinset v r).mp hrv))
  have h := card_le_card sub
  rwa [G.card_neighborFinset_eq_degree, hr] at h

end TIR3.RootedExploration

#print axioms TIR3.RootedExploration.adjacent_predecessor
#print axioms TIR3.RootedExploration.exists_rooted_exploration
#print axioms TIR3.RootedExploration.four_vertices_leaf_degree_three
