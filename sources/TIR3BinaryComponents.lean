import TIR3BlockTrace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open scoped BigOperators
open Finset

namespace TIR3.Support

noncomputable section

variable {V I D : Type*} [AddCommGroup V] [Module F V] [DecidableEq I] [DecidableEq D]
variable (col : I → V) (block : I → D)

def MinimalZero (s : Finset I) : Prop :=
  s.Nonempty ∧ (∑ i ∈ s, col i) = 0 ∧
  ∀ t ⊂ s, t.Nonempty → (∑ i ∈ t, col i) ≠ 0

/-- Decompose binary dependencies into minimal ones by induction on support. -/
theorem project_zero_of_minimal
    (mono : ∀ s, MinimalZero col s → ∃ b, ∀ i ∈ s, block i = b)
    (s : Finset I) (hz : (∑ i ∈ s, col i) = 0) (b : D) :
    (∑ i ∈ s.filter (fun i => block i = b), col i) = 0 := by
  classical
  induction' s using Finset.strongInductionOn with s ih
  by_cases h : s.Nonempty
  · by_cases hm : MinimalZero col s
    · obtain ⟨b', hb⟩ := mono s hm
      by_cases he : b' = b
      · have eq : s.filter (fun i => block i = b) = s :=
          Finset.filter_true_of_mem (fun i hi => (hb i hi).trans he)
        rwa [eq]
      · have eq : s.filter (fun i => block i = b) = ∅ := by
          ext i
          simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
          rintro ⟨hi,hq⟩
          exact he ((hb i hi).symm.trans hq)
        simp [eq]
    · have ht : ∃ t ⊂ s, t.Nonempty ∧ (∑ i ∈ t, col i) = 0 := by
        apply Classical.byContradiction
        intro hn
        apply hm
        refine ⟨h,hz,fun t hts ht hz' => hn ⟨t,hts,ht,hz'⟩⟩
      obtain ⟨t, hts, ht, hzero⟩ := ht
      have hrest := Finset.sum_sdiff hts.1 (f := col)
      rw [hz,hzero,add_zero] at hrest
      have restlt : s \ t ⊂ s := by
        obtain ⟨i,hi⟩ := ht
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
        intro eq
        have hmem : i ∈ s \ t := eq.symm ▸ hts.1 hi
        exact (Finset.mem_sdiff.mp hmem).2 hi
      have hs' : t.filter (fun i => block i = b) ⊆ s.filter (fun i => block i = b) := by
        intro i hi
        obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hts.1 hi,hb⟩
      have E : (s.filter (fun i => block i = b)) \ (t.filter (fun i => block i = b)) =
          (s \ t).filter (fun i => block i = b) := by
        ext i
        simp only [Finset.mem_sdiff,Finset.mem_filter]
        tauto
      have H := Finset.sum_sdiff hs' (f := col)
      rw [E,ih (s \ t) restlt hrest,ih t hts hzero,add_zero] at H
      exact H.symm
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Over F₂, a span consists of sums indexed by finite subsets. -/
theorem subset_sum_of_span [Fintype I] (P : I → Prop) [DecidablePred P]
    {x : V} (hx : x ∈ Submodule.span F (col '' {i | P i})) :
    ∃ s : Finset I, (∀ i ∈ s, P i) ∧ (∑ i ∈ s, col i) = x := by
  classical
  obtain ⟨c, hc⟩ := (Fintype.mem_span_image_iff_exists_fun F).mp hx
  let t : Finset {i // P i} := univ.filter (fun i => c i = 1)
  have he (i : {i // P i}) : c i • col i =
      if c i = 1 then col i else 0 := by
    obtain h | h : c i = 0 ∨ c i = 1 := by
      generalize c i = k
      fin_cases k <;> simp
    · simp [h]
    · simp [h]
  refine ⟨t.map (Function.Embedding.subtype P), ?_, ?_⟩
  · intro i hi
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hi
    exact w.property
  · simp_rw [he, ← Finset.sum_filter] at hc
    exact (Finset.sum_map _ _ _).trans hc

def blockSpan (b : D) : Submodule F V := Submodule.span F (col '' {i | block i = b})

theorem col_mem_blockSpan (i : I) : col i ∈ blockSpan col block (block i) :=
  Submodule.subset_span ⟨i,rfl,rfl⟩

/-- The spans of blocks containing all minimal dependencies are independent. -/
theorem spans_independent [Fintype I]
    (mono : ∀ s, MinimalZero col s → ∃ b, ∀ i ∈ s, block i = b) :
    iSupIndep (blockSpan col block) := by
  classical
  apply iSupIndep_def.mpr
  intro b
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  let other : Submodule F V := Submodule.span F (col '' {i | block i ≠ b})
  have hs : (⨆ j, ⨆ (_ : j ≠ b), blockSpan col block j) ≤ other := by
    refine iSup_le (fun j => iSup_le (fun hn => ?_))
    apply Submodule.span_mono
    rintro u ⟨i,hi,rfl⟩
    exact ⟨i,fun hb => hn (hi.symm.trans hb),rfl⟩
  obtain ⟨s,hS,eqS⟩ := subset_sum_of_span col (fun i => block i = b) hx₁
  obtain ⟨t,hT,eqT⟩ := subset_sum_of_span col (fun i => block i ≠ b) (hs hx₂)
  have hd : Disjoint s t := Finset.disjoint_left.mpr fun i hi ht => hT i ht (hS i hi)
  have hz : (∑ i ∈ s ∪ t, col i) = 0 := by
    rw [Finset.sum_union hd,eqS,eqT,← two_smul F]
    have h2 : (2 : F) = 0 := by decide
    rw [h2,zero_smul]
  have E : (s ∪ t).filter (fun i => block i = b) = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
      rcases Finset.mem_union.mp hi with h|h
      · exact h
      · exact False.elim (hT i h hb)
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hi,hS i hi⟩
  have H := project_zero_of_minimal col block mono (s ∪ t) hz b
  rwa [E,eqS] at H

#print axioms project_zero_of_minimal
#print axioms subset_sum_of_span
#print axioms spans_independent

end
end TIR3.Support
