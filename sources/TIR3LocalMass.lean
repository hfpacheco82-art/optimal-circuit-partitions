import M08V87MaskEncoding
import Mathlib.Tactic.Linarith

namespace TIR3.LocalMass

/-- After classifying local masks into the eight nonzero types, the
coverage equations and one tight incidence determine the free masses. -/
theorem local_chart (a b c d t s v w : ℝ)
    (h0 : a + t = 1) (h1 : b + d + t + v = 1) (h2 : c + d + t + w = 1)
    (h3 : s + v + w = 1) (htight : b + c + s = 1) :
    a = d + v + w ∧ b = w ∧ c = v ∧ t = 1 - d - v - w ∧ s = 1 - v - w := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- Exact active masses of the majority incidences, not an estimate. -/
theorem majority_excess (a b c d t s v w : ℝ)
    (h0 : a + t = 1) (h1 : b + d + t + v = 1) (h2 : c + d + t + w = 1)
    (h3 : s + v + w = 1) (htight : b + c + s = 1) :
    a + c + d + s + v - 1 = 2 * (d + v) ∧
    a + b + d + s + w - 1 = 2 * (d + w) := by
  obtain ⟨A,B,C,T,S⟩ := local_chart a b c d t s v w h0 h1 h2 h3 htight
  constructor <;> linarith

theorem no_double_at_fully_tight (a b c d t s v w : ℝ)
    (h0 : a + t = 1) (h1 : b + d + t + v = 1) (h2 : c + d + t + w = 1)
    (h3 : s + v + w = 1) (htight : b + c + s = 1)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (F1 : a + c + d + s + v = 1) (F2 : a + b + d + s + w = 1) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ t = 1 ∧ s = 1 ∧ v = 0 ∧ w = 0 := by
  obtain ⟨M1,M2⟩ := majority_excess a b c d t s v w h0 h1 h2 h3 htight
  obtain ⟨A,B,C,T,S⟩ := local_chart a b c d t s v w h0 h1 h2 h3 htight
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem one_free_incidence (a b c d t s v w : ℝ)
    (h0 : a + t = 1) (h1 : b + d + t + v = 1) (h2 : c + d + t + w = 1)
    (h3 : s + v + w = 1) (htight : b + c + s = 1)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) (hS : 0 ≤ s)
    (F1 : a + c + d + s + v = 1) :
    a = w ∧ b = w ∧ c = 0 ∧ d = 0 ∧ t = 1 - w ∧ s = 1 - w ∧ v = 0 ∧
    w = (a + b + d + s + w - 1) / 2 ∧ w ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨M1,M2⟩ := majority_excess a b c d t s v w h0 h1 h2 h3 htight
  obtain ⟨A,B,C,T,S⟩ := local_chart a b c d t s v w h0 h1 h2 h3 htight
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hw,?_⟩ <;> linarith

end TIR3.LocalMass

#print axioms TIR3.LocalMass.local_chart
#print axioms TIR3.LocalMass.majority_excess
#print axioms TIR3.LocalMass.no_double_at_fully_tight
#print axioms TIR3.LocalMass.one_free_incidence
