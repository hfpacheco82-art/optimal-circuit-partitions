import M07V81TriangleFaceUnique

namespace TIR2.V81.Triangle
/-- Local variables of the projected triangular geometry. The projection
identifies the three missing-port lift masses separately, not merely their
sum. No assumption of feasibility on a whole graph is made here. -/
structure Mixture where
  triangle : ℝ
  full : ℝ
  b0 : ℝ
  b1 : ℝ
  b2 : ℝ

noncomputable def Mixture.Q (a : Mixture) : ℝ := a.full + a.b0 + a.b1 + a.b2
noncomputable def Mixture.cover0 (a : Mixture) : ℝ := a.triangle + a.Q-a.b0
noncomputable def Mixture.cover1 (a : Mixture) : ℝ := a.triangle + a.Q-a.b1
noncomputable def Mixture.cover2 (a : Mixture) : ℝ := a.triangle + a.Q-a.b2

/-- The four-observer fibre has one exact remaining direction. -/
theorem mixture_same_cover_and_external_iff (a b : Mixture) :
    (a.cover0=b.cover0 ∧ a.cover1=b.cover1 ∧ a.cover2=b.cover2 ∧ a.triangle=b.triangle) ↔
      (a.triangle=b.triangle ∧ ∃ c : ℝ, a.full-b.full= -2*c ∧
        a.b0-b.b0=c ∧ a.b1-b.b1=c ∧ a.b2-b.b2=c) := by
  constructor
  · rintro ⟨h0,h1,h2,ht⟩
    refine ⟨ht,a.b0-b.b0,?_,rfl,?_,?_⟩ <;>
      unfold Mixture.cover0 Mixture.cover1 Mixture.cover2 Mixture.Q at * <;> linarith
  · rintro ⟨ht,c,hF,h0,h1,h2⟩
    refine ⟨?_,?_,?_,ht⟩ <;> simp only [Mixture.cover0,Mixture.cover1,Mixture.cover2,Mixture.Q] <;> linarith

/-- After one internal oriented exit is added the alternative observer
catalogue found by Compilador determines the local mixture exactly. -/
theorem mixture_five_observations_injective (a b : Mixture)
    (h0 : a.cover0=b.cover0) (h1 : a.cover1=b.cover1) (h2 : a.cover2=b.cover2)
    (ht : a.triangle=b.triangle) (hb : a.b0=b.b0) : a=b := by
  obtain ⟨_,c,hF,hB0,hB1,hB2⟩ := (mixture_same_cover_and_external_iff a b).mp ⟨h0,h1,h2,ht⟩
  have hc : c=0 := by linarith
  cases a
  cases b
  congr <;> dsimp only at * <;> linarith

/-- Binarizing mixture masses would hide this obstruction. The witness is
in the real nonnegative cone and does not assert global LP realizability. -/
theorem mixture_four_observations_not_sufficient :
    ∃ a b : Mixture, (a.triangle ≥ 0 ∧ a.full ≥ 0 ∧ a.b0 ≥ 0 ∧ a.b1 ≥ 0 ∧ a.b2 ≥ 0) ∧
      (b.triangle ≥ 0 ∧ b.full ≥ 0 ∧ b.b0 ≥ 0 ∧ b.b1 ≥ 0 ∧ b.b2 ≥ 0) ∧
      a.cover0=b.cover0 ∧ a.cover1=b.cover1 ∧ a.cover2=b.cover2 ∧ a.triangle=b.triangle ∧ a.Q≠b.Q := by
  refine ⟨⟨0,0,1,1,1⟩,⟨0,2,0,0,0⟩,?_⟩
  norm_num [Mixture.cover0,Mixture.cover1,Mixture.cover2,Mixture.Q]

#print axioms mixture_same_cover_and_external_iff
#print axioms mixture_five_observations_injective
#print axioms mixture_four_observations_not_sufficient
end TIR2.V81.Triangle
