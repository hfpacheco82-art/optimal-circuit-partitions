import M07V81TriangleFaceObservation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic
open scoped BigOperators
namespace TIR2.M08.V88

/-- State order: (neither, first, second, both); the last read observes neither. -/
def read (a b c d : ℝ) : ℝ × ℝ × ℝ := (b+d,c+d,a)

theorem inversion (a b c d : ℝ) (hs : a+b+c+d=1) :
    let (h₁,h₂,z) := read a b c d
    a=z ∧ b=1-h₂-z ∧ c=1-h₁-z ∧ d=h₁+h₂+z-1 := by
  dsimp [read]
  constructor
  · rfl
  constructor
  · linarith
  constructor <;> linarith

theorem reconstructed_admissible (h₁ h₂ z : ℝ) :
    (0 ≤ z ∧ 0 ≤ 1-h₂-z ∧ 0 ≤ 1-h₁-z ∧ 0 ≤ h₁+h₂+z-1) ↔
      max 0 (1-h₁-h₂) ≤ z ∧ z ≤ min (1-h₁) (1-h₂) := by
  rw [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨⟨ha, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    exact ⟨ha, by linarith, by linarith, by linarith⟩

theorem admissible_read_iff (h₁ h₂ z : ℝ) :
    (∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d=1 ∧
      read a b c d = (h₁,h₂,z)) ↔
      max 0 (1-h₁-h₂) ≤ z ∧ z ≤ min (1-h₁) (1-h₂) := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,hs,hr⟩
    obtain ⟨h₁',h₂',z'⟩ := (show b+d=h₁ ∧ c+d=h₂ ∧ a=z by simpa [read] using hr)
    apply (reconstructed_admissible h₁ h₂ z).mp
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro h
    obtain ⟨ha,hb,hc,hd⟩ := (reconstructed_admissible h₁ h₂ z).mpr h
    exact ⟨z,1-h₂-z,1-h₁-z,h₁+h₂+z-1,ha,hb,hc,hd,by ring,by simp [read] <;> constructor <;> ring⟩

/-- The entire kernel of the two marginal reads and the total mass. -/
theorem marginal_kernel (a b c d : ℝ) :
    a+b+c+d=0 ∧ b+d=0 ∧ c+d=0 ↔
      ∃ κ : ℝ, a=κ ∧ b = -κ ∧ c = -κ ∧ d=κ := by
  constructor
  · rintro ⟨h,hb,hc⟩
    exact ⟨d,by linarith,by linarith,by linarith,rfl⟩
  · rintro ⟨κ,rfl,rfl,rfl,rfl⟩
    exact ⟨by ring,by ring,by ring⟩

theorem mixtures_invisible :
    (read (1/2) 0 0 (1/2)).1 = (read 0 (1/2) (1/2) 0).1 ∧
    (read (1/2) 0 0 (1/2)).2.1 = (read 0 (1/2) (1/2) 0).2.1 ∧
    (read (1/2) 0 0 (1/2)).2.2 ≠ (read 0 (1/2) (1/2) 0).2.2 := by
  norm_num [read]

/-- At every interior pair of marginals the additional reading has positive range. -/
theorem interior_ambiguity (x y : ℝ) (hx : 0 < x) (hX : x < 1)
    (hy : 0 < y) (hY : y < 1) :
    max 0 (1-x-y) < min (1-x) (1-y) := by
  rw [lt_min_iff, max_lt_iff, max_lt_iff]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end TIR2.M08.V88
