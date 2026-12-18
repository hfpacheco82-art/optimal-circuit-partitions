import Mathlib.Tactic

namespace TIR3.PaletteRedundancy

/-- Counting core of Lemma 8.1. The hypotheses are the degree-sum identity,
the capacity of the later degree-two vertices and degree-three vertices to
absorb excess earlier neighbours, and two simple-graph degree obstructions.
The construction of the vertex order and the physical palette interpretation
are separate obligations. -/
theorem redundancy_lower_bound
    (t d₁ d₂ h β : ℕ)
    (low : 1 ≤ d₁ + d₂)
    (degreeSum : 2 * β + d₁ = 2 + t)
    (four : 1 ≤ t → 4 ≤ t + d₁ + d₂)
    (noFourLeaf : d₁ = 1 → d₂ = 0 → t ≠ 3)
    (positive : d₁ + d₂ ≤ 2 → 1 ≤ t)
    (absorb : β ≤ 2 * h + (d₂ - 1)) :
    3 ≤ d₁ + d₂ + h := by
  by_contra hn
  have small : d₁ + d₂ ≤ 2 := by omega
  have ht := positive small
  have hb := four ht
  by_cases hd₂ : d₂ = 0
  · by_cases hd₁ : d₁ = 1
    · have hnot := noFourLeaf hd₁ hd₂
      omega
    · omega
  · omega

/-- Given the structural discovery count, the palette union has size at
most the number of vertices. The retained h vertices add no new colour. -/
theorem palette_capacity_counting
    (t d₁ d₂ h β palette : ℕ)
    (low : 1 ≤ d₁ + d₂)
    (degreeSum : 2 * β + d₁ = 2 + t)
    (four : 1 ≤ t → 4 ≤ t + d₁ + d₂)
    (noFourLeaf : d₁ = 1 → d₂ = 0 → t ≠ 3)
    (positive : d₁ + d₂ ≤ 2 → 1 ≤ t)
    (absorb : β ≤ 2 * h + (d₂ - 1))
    (discovery : palette + h ≤ 3 + t) :
    palette ≤ t + d₁ + d₂ := by
  have hcount := redundancy_lower_bound t d₁ d₂ h β low degreeSum
    four noFourLeaf positive absorb
  omega

end TIR3.PaletteRedundancy

#print axioms TIR3.PaletteRedundancy.redundancy_lower_bound
#print axioms TIR3.PaletteRedundancy.palette_capacity_counting
