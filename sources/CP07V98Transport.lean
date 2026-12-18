import CP07V97Spectrum
import Mathlib.Data.Finset.SymmDiff

namespace CP07V98
open scoped symmDiff BigOperators
noncomputable section

/-- Exact counting law for reversals. The pointwise identity is summed over
A∪B∪C, so no finiteness assumption on the ambient label type is needed. -/
theorem symmDiff_transport {E : Type*} [DecidableEq E] (A B C : Finset E) :
    (A ∆ B).card + (B ∆ C).card =
      (A ∆ C).card + 2 * ((A ∆ B) ∩ (B ∆ C)).card := by
  let U := A ∪ B ∪ C
  have count {S : Finset E} (h : S ⊆ U) :
      (∑ e ∈ U, if e ∈ S then 1 else 0) = S.card := by
    rw [Finset.sum_boole]
    have E : U.filter (fun e => e ∈ S) = S := by
      ext e
      constructor
      · exact fun he => (Finset.mem_filter.mp he).2
      · exact fun he => Finset.mem_filter.mpr ⟨h he,he⟩
    rw [E]; rfl
  have sub : ∀ X Y : Finset E, X ⊆ U → Y ⊆ U → X ∆ Y ⊆ U := by
    intro X Y hx hy e he
    rcases Finset.mem_symmDiff.mp he with h|h
    · exact hx h.1
    · exact hy h.1
  have hA : A ⊆ U := by intro e he; exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  have hB : B ⊆ U := by intro e he; exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
  have hC : C ⊆ U := by intro e he; exact Finset.mem_union_right _ he
  have hab := sub A B hA hB
  have hbc := sub B C hB hC
  have hac := sub A C hA hC
  have hi : (A ∆ B) ∩ (B ∆ C) ⊆ U := fun _ h => hab (Finset.mem_inter.mp h).1
  rw [← count hab, ← count hbc, ← count hac, ← count hi, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;>
    simp [Finset.mem_symmDiff, ha,hb,hc]

def treeDistance {E : Type*} [DecidableEq E] (A B : Finset E) : ℕ := 2*(A ∆ B).card

theorem treeDistance_debt {E : Type*} [DecidableEq E] (A B C : Finset E) :
    treeDistance A B + treeDistance B C - treeDistance A C =
      4*((A ∆ B) ∩ (B ∆ C)).card := by
  have h := symmDiff_transport A B C
  unfold treeDistance
  omega

theorem treeDistance_triangle_eq_iff {E : Type*} [DecidableEq E] (A B C : Finset E) :
    treeDistance A B + treeDistance B C = treeDistance A C ↔
      Disjoint (A ∆ B) (B ∆ C) := by
  have h := symmDiff_transport A B C
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  unfold treeDistance
  omega

/-- Both sides of a positive-difference region have equally many pieces. -/
theorem region_piece_counts (a b : ℕ) :
    2*b + a + (a+1) = 2*(a+b)+1 ∧ 2*a + b + (b+1) = 2*(a+b)+1 := by omega

def RegionEffects (d : ℕ) (port : Bool) : Set ℤ :=
  if port then CP07V97.OpenEffects (2*d) else CP07V97.ClosedEffects (2*d+1)

theorem region_effects_bound (d : ℕ) (port : Bool) (x : ℤ)
    (hx : x ∈ RegionEffects d port) : |x| ≤ 2*(d : ℤ) := by
  rw [abs_le]
  cases port
  · exact (CP07V97.v98_closed_region_spectrum d x).mp hx |>.2
  · exact (CP07V97.v97_spectrum d x).mp hx

theorem region_effects_attain (d : ℕ) (port : Bool) :
    (2*(d : ℤ)) ∈ RegionEffects d port := by
  cases port
  · apply (CP07V97.v98_closed_region_spectrum d _).mpr
    exact ⟨⟨d,by ring⟩,by omega,le_rfl⟩
  · exact (CP07V97.v97_spectrum d _).mpr ⟨by omega,le_rfl⟩

/-- Region-wise masks can be chosen independently in the product contract.
This establishes the exactly attained distance from its regional input;
the physical extraction of those inputs is separate. -/
theorem region_product_radius {I : Type*} [Fintype I] (d : I → ℕ) (port : I → Bool) :
    (∀ x : I → ℤ, (∀ i, x i ∈ RegionEffects (d i) (port i)) →
      |∑ i, x i| ≤ ∑ i, 2*(d i : ℤ)) ∧
    (∃ x : I → ℤ, (∀ i, x i ∈ RegionEffects (d i) (port i)) ∧
      (∑ i, x i) = ∑ i, 2*(d i : ℤ)) := by
  constructor
  · intro x hx
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => region_effects_bound (d i) (port i) _ (hx i)))
  · exact ⟨fun i => 2*(d i : ℤ), fun i => region_effects_attain (d i) (port i), rfl⟩

/-- If matching pieces may be swapped in both directions, no optimum can
improve, so the two components have equal cardinality. -/
theorem component_count_balance (x y : ℕ) (vx vy : ℤ)
    (left_swap : vx - x + y ≤ vx) (right_swap : vy - y + x ≤ vy) : x = y := by omega

end
end CP07V98
