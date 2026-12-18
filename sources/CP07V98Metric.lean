import CP05Walsh
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

namespace CP07V98
open scoped BigOperators
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The selected passage is the complement of the union of the closed pieces.
The full partition conditions are retained; they are not needed for separation. -/
structure Partition (Ω : Type*) [DecidableEq Ω] where
  closed : Finset (Finset Ω)
  nonempty_piece : ∀ C ∈ closed, C.Nonempty
  pairwise_disjoint : (closed : Set (Finset Ω)).PairwiseDisjoint id

def Partition.passage (P : Partition Ω) : Finset Ω := (P.closed.biUnion id)ᶜ

def Partition.mass (P : Partition Ω) (C : Finset Ω) : ℝ := if C ∈ P.closed then 1 else 0

def Partition.count (P : Partition Ω) := CP05Walsh.reading P.mass

omit [Fintype Ω] in
theorem Partition.mass_empty (P : Partition Ω) : P.mass ∅ = 0 := by
  apply if_neg
  exact fun h => Finset.not_nonempty_empty (P.nonempty_piece ∅ h)

def center (z : Finset Ω → ℝ) (C : Finset Ω) : ℝ :=
  z C - if C = ∅ then ∑ A, z A else 0

theorem walsh_center (z : Finset Ω → ℝ) (H : Finset Ω) :
    CP05Walsh.walsh (center z) H = -2 * CP05Walsh.reading z H := by
  simp only [CP05Walsh.walsh, center, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul]
  have h := CP05Walsh.walsh_eq_total_sub z H
  simp only [CP05Walsh.walsh] at h
  have E' : (∑ A : Finset Ω, if A = ∅ then (∑ B, z B) * CP05Walsh.chi H A else 0) = ∑ B, z B := by
    rw [Finset.sum_ite_eq']; simp [CP05Walsh.chi]
  rw [E', h]
  ring

theorem Partition.count_injective : Function.Injective (Partition.count (Ω := Ω)) := by
  intro P Q h
  have C : center P.mass = center Q.mass := by
    apply CP05Walsh.walsh_injective
    funext H
    rw [walsh_center, walsh_center]
    exact congrArg (fun f : Finset Ω → ℝ => -2 * f H) h
  have E : P.closed = Q.closed := by
    ext A
    by_cases hA : A = ∅
    · subst A
      exact iff_of_false (fun k => Finset.not_nonempty_empty (P.nonempty_piece ∅ k))
        (fun k => Finset.not_nonempty_empty (Q.nonempty_piece ∅ k))
    have L := congrFun C A
    simp only [center, hA, if_false, sub_zero, Partition.mass] at L
    by_cases hp : A ∈ P.closed <;> by_cases hq : A ∈ Q.closed <;>
      simp_all
  cases P; cases Q; cases E; rfl

def radius (P Q : Partition Ω) : ℝ :=
  Finset.univ.sup' ⟨∅,Finset.mem_univ _⟩ (fun H => |P.count H - Q.count H|)

theorem abs_le_radius (P Q : Partition Ω) (H : Finset Ω) :
    |P.count H - Q.count H| ≤ radius P Q :=
  Finset.le_sup' (fun K => |P.count K - Q.count K|) (Finset.mem_univ H)

theorem radius_le (P Q : Partition Ω) (r : ℝ)
    (h : ∀ H, |P.count H - Q.count H| ≤ r) : radius P Q ≤ r :=
  Finset.sup'_le _ _ (fun H _ => h H)

theorem radius_nonneg (P Q : Partition Ω) : 0 ≤ radius P Q :=
  (abs_nonneg _).trans (abs_le_radius P Q ∅)

theorem radius_self (P : Partition Ω) : radius P P = 0 := by
  apply le_antisymm _ (radius_nonneg P P)
  apply radius_le
  simp

theorem radius_eq_zero_iff (P Q : Partition Ω) : radius P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    apply Partition.count_injective
    funext H
    have H' := abs_le_radius P Q H
    rw [h, abs_le] at H'
    exact sub_eq_zero.mp (le_antisymm H'.2 (by simpa using H'.1))
  · rintro rfl
    exact radius_self P

theorem radius_comm (P Q : Partition Ω) : radius P Q = radius Q P := by
  unfold radius
  simp_rw [abs_sub_comm (P.count _) (Q.count _)]

theorem radius_triangle (P Q R : Partition Ω) :
    radius P R ≤ radius P Q + radius Q R := by
  apply radius_le
  intro H
  calc
    |P.count H - R.count H| ≤ |P.count H - Q.count H| + |Q.count H - R.count H| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (abs_le_radius P Q H) (abs_le_radius Q R H)

end
end CP07V98
