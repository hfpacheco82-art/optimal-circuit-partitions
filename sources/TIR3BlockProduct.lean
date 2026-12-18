import TIR3BlockTrace

open scoped BigOperators
open Finset

namespace TIR3.Support

noncomputable section

variable {O I D : Type*} [Fintype O] [DecidableEq O] [Fintype I] [Fintype D]
variable [DecidableEq D]
variable (col : I → O → F) (occBlock : O → D) (block : I → D)
variable (z : I → ℝ)

def maskProject (b : D) (H : O → F) := fun p => if occBlock p = b then H p else 0

theorem mask_projects_sum (H : O → F) : (∑ b, maskProject occBlock b H) = H := by
  ext p
  simp [maskProject,Finset.sum_ite_eq']

/-- Geometry obtained by applying occurrence_rows_one_block to the
positive feasible point. It is a property of the fixed support. -/
def LocalColumns : Prop := ∀ i p, col i p ≠ 0 → block i = occBlock p

theorem trace_maskProject (h : LocalColumns col occBlock block) (H : O → F) (b : D) :
    trace col (maskProject occBlock b H) = project block b (trace col H) := by
  ext i
  change (∑ p, maskProject occBlock b H p * col i p) = if block i = b then (∑ p, H p * col i p) else 0
  by_cases hi : block i = b
  · rw [if_pos hi]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hz : col i p = 0
    · simp [hz]
    · have hp := (h i p hz).symm.trans hi
      simp [maskProject,hp]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : occBlock p = b
    · have hz : col i p = 0 := by
        by_contra hn
        exact hi ((h i p hn).trans hp)
      simp [hz]
    · simp [maskProject,hp]

def OddRows : Prop := ∀ H, maskParity H = 1 → 1 ≤ cost z (trace col H)

def LocalOddRows : Prop :=
  ∀ b H, (∀ p, occBlock p ≠ b → H p = 0) →
    maskParity H = 1 → 1 ≤ cost z (project block b (trace col H))

/-- The odd constraints localize to masks supported in a physical block.
A global odd mask has an odd restriction in at least one such block. -/
theorem odd_rows_factor (h : LocalColumns col occBlock block) (hn : ∀ i, 0 ≤ z i) :
    OddRows col z ↔ LocalOddRows col occBlock block z := by
  constructor
  · intro rows b H hH hp
    have e : maskProject occBlock b H = H := by
      ext p
      by_cases q : occBlock p = b
      · simp [maskProject,q]
      · simp [maskProject,q,hH p q]
    rw [← trace_maskProject col occBlock block h, e]
    exact rows H hp
  · intro rows H hp
    have Par : (∑ b, maskParity (maskProject occBlock b H)) = 1 := by
      rw [← map_sum, mask_projects_sum, hp]
    have state : ∃ b, maskParity (maskProject occBlock b H) = 1 := by
      by_contra hn'
      have allzero (b : D) : maskParity (maskProject occBlock b H) = 0 := by
        have hne : maskParity (maskProject occBlock b H) ≠ 1 := fun k => hn' ⟨b,k⟩
        revert hne
        generalize maskParity (maskProject occBlock b H) = k
        fin_cases k <;> simp
      simp [allzero] at Par
    obtain ⟨b, hb⟩ := state
    have own : ∀ p, occBlock p ≠ b → maskProject occBlock b H p = 0 := by
      intro p hne
      simp [maskProject,hne]
    have hloc := rows b (maskProject occBlock b H) own hb
    have e : project block b (trace col (maskProject occBlock b H)) =
        project block b (trace col H) := by
      rw [trace_maskProject col occBlock block h]
      ext i
      by_cases h : block i = b <;> simp [project,h]
    rw [e] at hloc
    have htotal := sum_cost_projects z block (trace col H)
    rw [← htotal]
    exact hloc.trans (Finset.single_le_sum
      (f := fun b => cost z (project block b (trace col H)))
      (fun a _ => cost_nonneg z hn _) (Finset.mem_univ _))

end

#print axioms trace_maskProject
#print axioms odd_rows_factor

end TIR3.Support
