import TIR3BlockBound

open scoped BigOperators
namespace TIR3.Support
noncomputable section

variable {I D O K : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
variable (block : I → D)

def indexBlocks : I ≃ Sigma (Idx block) where
  toFun i := ⟨block i,⟨i,rfl⟩⟩
  invFun i := i.2.val
  left_inv _ := rfl
  right_inv i := by
    obtain ⟨d,i,hi⟩ := i
    cases hi
    rfl

theorem additive_value (z : I → ℝ) : (∑ i, z i) = ∑ d, ∑ i : Idx block d, z i.val := by
  classical
  calc
    _ = ∑ u : Sigma (Idx block), z u.2.val := ((indexBlocks block).sum_comp (fun i => z i.2.val))
    _ = _ := Fintype.sum_sigma (fun u : Sigma (Idx block) => z u.2.val)

theorem lcm_blocks (q : I → ℚ) :
    commonDen q = Finset.univ.lcm (fun d : D => commonDen (fun i : Idx block d => q i.val)) := by
  classical
  have H (a : ℕ) :
      commonDen q ∣ a ↔ Finset.univ.lcm (fun d : D => commonDen (fun i : Idx block d => q i.val)) ∣ a := by
    simp only [Finset.lcm_dvd_iff, Finset.mem_univ, true_implies, commonDen_spec]
    exact ⟨fun h _ i => h i.val, fun h i => h (block i) ⟨i,rfl⟩⟩
  exact Nat.dvd_antisymm ((H _).2 dvd_rfl) ((H _).1 dvd_rfl)

variable [Fintype O] [DecidableEq O] [Fintype K]
variable (col : I → O → F) (ob : O → D) (term : K → O → F) (tb : K → D)

theorem optimal_blocks (hl : LocalColumns col ob block)
    (ht : ∀ t i, trace col (term t) i ≠ 0 → block i = tb t) (z : I → ℝ) :
    MaximalIn {w | GlobalFeasible col term w} (fun w => ∑ i, w i) z ↔
      ∀ d, MaximalIn (localSet col ob block term tb d) (fun u => ∑ i, u i) (splitWeights block z d) := by
  classical
  rw [← optimal_product (localSet col ob block term tb) (fun _ u => ∑ i, u i) (splitWeights block z)]
  have hf (w : I → ℝ) : GlobalFeasible col term w ↔
      splitWeights block w ∈ Set.pi Set.univ (localSet col ob block term tb) := by
    simpa only [Set.mem_pi, Set.mem_univ, true_implies] using
      (feasible_product col ob block term tb hl ht w)
  have hg (w : I → ℝ) : (∑ i, w i) = ∑ d, ∑ i, splitWeights block w d i := additive_value block w
  constructor
  · rintro ⟨hz,hm⟩
    refine ⟨(hf z).1 hz, fun y hy => ?_⟩
    obtain ⟨w,rfl⟩ := (splitWeights block).surjective y
    change (∑ d, ∑ i, splitWeights block w d i) ≤ ∑ d, ∑ i, splitWeights block z d i
    rw [← hg w, ← hg z]
    exact hm w ((hf w).2 hy)
  · rintro ⟨hz,hm⟩
    refine ⟨(hf z).2 hz,fun w hw => ?_⟩
    change (∑ i, w i) ≤ ∑ i, z i
    rw [hg w,hg z]
    exact hm _ ((hf w).1 hw)

#print axioms additive_value
#print axioms lcm_blocks
#print axioms optimal_blocks
end
end TIR3.Support
