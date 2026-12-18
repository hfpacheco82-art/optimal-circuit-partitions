import TIR3MomentSupport
import TIR3StirlingNormalized

namespace TIR3.MetricMoments
open scoped BigOperators
open TIR2.Walsh
open TIR3.StirlingRegroup
noncomputable section

/-- The normalized Fourier coefficient printed in Proposition 11.3. -/
theorem power_spectrum_stirling {m : ℕ} (k : ℕ) (a : G m) :
    hat (fun x => (hamming x : ℝ)^k) a / (2 : ℝ)^m =
    (-1 : ℝ)^(degreeSupport a).card *
    ∑ l ∈ Finset.Icc (degreeSupport a).card (min k m),
      ((m-(degreeSupport a).card).choose (l-(degreeSupport a).card) *
          (l.factorial * stirlingSecond k l) : ℕ) / (2 : ℝ)^l := by
  classical
  rw [power_spectrum, mul_div_assoc, normalized_image_weights k (degreeSupport a)]

#print axioms power_spectrum_stirling
end
end TIR3.MetricMoments
