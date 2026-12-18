import TIR3K4FullLP

open scoped BigOperators
open TIR2.M08.V88 TIR2.CP07.V99.AM11 TIR2.V87.AM13
open TIR3.K4Geometry

namespace TIR3.K4FullLP

/-- The witness in Theorem 10.1 lies in the full literal relaxation, including
every odd mask and the two separate terminal equations. Extremality is
for arbitrary real convex decompositions on the entire literal catalogue. -/
theorem article_theorem_10_1 :
    ∃ w : Catalogue → ℝ, LiteralFeasible (openSig label 0) w ∧
      terminalMass label 0 0 w = 1 ∧ terminalMass label 0 1 w = 1 ∧
      (∑ c, w c) = 5 ∧
      (∀ y : Catalogue → ℝ, LiteralFeasible (openSig label 0) y →
        terminalMass label 0 0 y = 1 → terminalMass label 0 1 y = 1 →
        (∑ c, y c) ≤ ∑ c, w c) ∧
      (Finset.univ.filter (fun c => 0 < w c)).card = 15 ∧
      (∀ c, 0 < w c → w c = (1:ℝ)/3) ∧
      ∀ (x y : Catalogue → ℝ) (a : ℝ), 0 < a → a < 1 →
        LiteralFeasible (openSig label 0) x → LiteralFeasible (openSig label 0) y →
        (∀ c, w c = a * x c + (1-a) * y c) → x = w ∧ y = w := by
  refine ⟨z,feasible,terminalLeft,terminalRight,value,optimal,count_positive,?_,extremal⟩
  intro c hc
  by_cases hm : c ∈ listed
  · simp [z,hm]
  · simp [z,hm] at hc

#print axioms article_theorem_10_1
end TIR3.K4FullLP
