import TIR3BinaryComponents
import TIR3FixedSupportLP

open scoped BigOperators
open Finset Relation

namespace TIR3.Support

noncomputable section

variable {O I : Type*} [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
variable (col : I → O → F)

def Meet (i j : I) := ∃ p : O, col i p ≠ 0 ∧ col j p ≠ 0
def InMinimalRelation (i j : I) :=
  ∃ s : Finset I, MinimalZero col s ∧ i ∈ s ∧ j ∈ s

/-- A minimal binary dependency cannot cross disjoint occurrence supports. -/
theorem minimal_same_intersection_component (i j : I)
    (link : InMinimalRelation col i j) : EqvGen (Meet col) i j := by
  classical
  rcases link with ⟨s, ⟨_, hz, hm⟩, hi, hj⟩
  let t := s.filter (fun k => EqvGen (Meet col) i k)
  have hits : i ∈ t := mem_filter.mpr ⟨hi,.refl _⟩
  have E : (∑ k ∈ t, col k) = 0 := by
    ext p
    have H := congrFun hz p
    simp only [Finset.sum_apply,Pi.zero_apply] at H ⊢
    by_cases h : ∃ k ∈ t, col k p ≠ 0
    · obtain ⟨k,hk,hkn⟩ := h
      rw [← H]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hat
      by_contra hn
      have ke := (mem_filter.mp hk).2
      have edge : Meet col k a := ⟨p,hkn,hn⟩
      exact hat (mem_filter.mpr ⟨ha,.trans _ _ _ ke (.rel _ _ edge)⟩)
    · apply Finset.sum_eq_zero
      intro k hk
      by_contra hn
      exact h ⟨k,hk,hn⟩
  have eq : t = s := by
    by_contra hn
    exact hm t (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hn⟩) ⟨i,hits⟩ E
  exact (mem_filter.mp (show j ∈ t from eq.symm ▸ hj)).2

abbrev Components := Quot (InMinimalRelation col)
def component (i : I) : Components col := Quot.mk _ i

local instance : DecidableEq (Components col) := Classical.decEq _

local instance : Fintype (Components col) :=
  Fintype.ofSurjective (component col) Quot.exists_rep

/-- Feasibility and strictly positive weights merge exactly the incidence
components that the binary matroid connects, including terminal rows. -/
theorem components_and_lp (z : I → ℝ) (hz : ∀ i, 0 < z i)
    {K : Type*} (terms : K → O → F) (termOdd : ∀ t, maskParity (terms t) = 1)
    (feas : GlobalFeasible col terms z) :
    (∀ i j, EqvGen (InMinimalRelation col) i j ↔ EqvGen (Meet col) i j) ∧
    ∃ (ob : O → Components col) (tb : K → Components col),
      LocalColumns col ob (component col) ∧
      (∀ t i, trace col (terms t) i ≠ 0 → component col i = tb t) ∧
      (∀ w, GlobalFeasible col terms w ↔ ∀ b,
        BlockFeasible col ob (component col) terms tb b
          (extend (component col) b (splitWeights (component col) w b))) := by
  classical
  let block := component col
  let U := blockSpan col block
  have spans : iSupIndep U := by
    apply spans_independent
    intro s hs
    obtain ⟨i,hi⟩ := hs.1
    exact ⟨block i,fun j hj => Quot.sound ⟨s,hs,hj,hi⟩⟩
  have mems (i : I) : col i ∈ U (block i) := col_mem_blockSpan col block i
  have obExists (p : O) : ∃ b, ∀ i, col i p ≠ 0 → block i = b :=
    occurrence_rows_one_block col block U spans mems z hz feas.2.2.1 feas.2.1 p
  have tbExists (t : K) : ∃ b, ∀ i, trace col (terms t) i ≠ 0 → block i = b :=
    odd_unit_mask_one_block col block U spans mems z hz feas.2.2.1 _ (termOdd t) (feas.2.2.2 t)
  choose ob hob using obExists
  choose tb htb using tbExists
  have meetIn i j (h : Meet col i j) : EqvGen (InMinimalRelation col) i j := by
    obtain ⟨p,hp,hq⟩ := h
    exact Quot.eqvGen_exact ((hob p i hp).trans (hob p j hq).symm)
  have hl : LocalColumns col ob block := fun i p => hob p i
  refine ⟨fun i j => ⟨fun h => (EqvGen.is_equivalence (Meet col)).eqvGen_iff.mp
      (EqvGen.mono (minimal_same_intersection_component col) h),
      fun h => (EqvGen.is_equivalence (InMinimalRelation col)).eqvGen_iff.mp
        (EqvGen.mono meetIn h)⟩, ob,tb,hl,htb,?_⟩
  intro w
  exact feasible_product col ob block terms tb hl htb w

#print axioms minimal_same_intersection_component
#print axioms components_and_lp

end
end TIR3.Support
