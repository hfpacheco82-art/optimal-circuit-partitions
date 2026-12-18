import TIR3BlockProduct

open scoped BigOperators
open Finset

namespace TIR3.Support

noncomputable section

variable {O I D K : Type*} [Fintype O] [DecidableEq O] [Fintype I] [Fintype D]
variable [DecidableEq D]
variable (col : I → O → F) (occBlock : O → D) (block : I → D)
variable (term : K → O → F) (termBlock : K → D)

def GlobalFeasible (z : I → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∀ p : O, cost z (fun i => col i p) = 1) ∧
  OddRows col z ∧ ∀ t, cost z (trace col (term t)) = 1

/-- Only the coordinates of the indicated block are used. -/
def BlockFeasible (b : D) (z : I → ℝ) : Prop :=
  (∀ i, block i = b → 0 ≤ z i) ∧
  (∀ p : O, occBlock p = b → cost z (project block b (fun i => col i p)) = 1) ∧
  (∀ H, (∀ p, occBlock p ≠ b → H p = 0) →
    maskParity H = 1 → 1 ≤ cost z (project block b (trace col H))) ∧
  ∀ t, termBlock t = b → cost z (project block b (trace col (term t))) = 1

theorem feasible_iff_blocks
    (hl : LocalColumns col occBlock block)
    (ht : ∀ t i, trace col (term t) i ≠ 0 → block i = termBlock t)
    (z : I → ℝ) :
    GlobalFeasible col term z ↔ ∀ b, BlockFeasible col occBlock block term termBlock b z := by
  have Eocc (p : O) : project block (occBlock p) (fun i => col i p) = fun i => col i p := by
    ext i
    by_cases h : block i = occBlock p
    · simp [project,h]
    · have h0 : col i p = 0 := by
        by_contra hn
        exact h (hl i p hn)
      simp [project,h0]
  have Eterm (t : K) :
      project block (termBlock t) (trace col (term t)) = trace col (term t) := by
    ext i
    by_cases h : block i = termBlock t
    · simp [project,h]
    · have h0 : trace col (term t) i = 0 := by
        by_contra hn
        exact h (ht t i hn)
      simp [project,h0]
  constructor
  · rintro ⟨hn,hc,ho,ht'⟩ b
    refine ⟨fun i _ => hn i, ?_, (odd_rows_factor col occBlock block z hl hn).mp ho b, ?_⟩
    · rintro p rfl
      rw [Eocc]
      exact hc p
    · rintro t rfl
      rw [Eterm]
      exact ht' t
  · intro rows
    have hn (i : I) := (rows (block i)).1 i rfl
    refine ⟨hn, ?_, (odd_rows_factor col occBlock block z hl hn).mpr (fun b => (rows b).2.2.1), ?_⟩
    · intro p
      simpa only [Eocc] using (rows (occBlock p)).2.1 p rfl
    · intro t
      simpa only [Eterm] using (rows (termBlock t)).2.2.2 t rfl

theorem cost_depends_on_block {z w : I → ℝ} (b : D)
    (same : ∀ i, block i = b → z i = w i) (f : I → F) :
    cost z (project block b f) = cost w (project block b f) := by
  unfold cost
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : block i = b <;> simp [same, project,hi]

theorem blockFeasible_congr {z w : I → ℝ} (b : D)
    (same : ∀ i, block i = b → z i = w i) :
    BlockFeasible col occBlock block term termBlock b z ↔
      BlockFeasible col occBlock block term termBlock b w := by
  unfold BlockFeasible
  simp_rw [cost_depends_on_block block b same]
  apply and_congr_left
  intro _
  constructor <;> intro hn i hi
  · rw [← same i hi]; exact hn i hi
  · rw [same i hi]; exact hn i hi

def extend (b : D) (w : {i : I // block i = b} → ℝ) : I → ℝ :=
  fun i => if h : block i = b then w ⟨i,h⟩ else 0

def splitWeights : (I → ℝ) ≃ ((b : D) → ({i : I // block i = b} → ℝ)) where
  toFun w _ i := w i.val
  invFun y i := y (block i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext b i
    obtain ⟨x,hx⟩ := i
    cases hx
    rfl

/-- The bijection of underlying coordinates restricts to the product of
the local feasible sets on a physically localized support. -/
theorem feasible_product
    (hl : LocalColumns col occBlock block)
    (ht : ∀ t i, trace col (term t) i ≠ 0 → block i = termBlock t)
    (z : I → ℝ) :
    GlobalFeasible col term z ↔
      ∀ b, BlockFeasible col occBlock block term termBlock b
        (extend block b (splitWeights block z b)) := by
  rw [feasible_iff_blocks col occBlock block term termBlock hl ht]
  apply forall_congr'
  intro b
  apply blockFeasible_congr col occBlock block term termBlock b
  intro i hi
  simp [extend,splitWeights,hi]

#print axioms feasible_iff_blocks
#print axioms feasible_product

end
end TIR3.Support
