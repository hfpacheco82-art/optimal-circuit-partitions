import CP07V99Frames

namespace TIR2.CP07.V99
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Catalogue data; equality to the Lean port enumeration is checked below. -/
def modelData7 : List (List Edge × List Group) := [
  ([(0, 1), (0, 2), (1, 2)], [(1, 1, 1)])]

theorem catalogue7 : models3Slice 7 = modelData7 := by decide +kernel

private theorem maskNo7_0 : hasCover 3 ([(0, 1), (0, 2), (1, 2)], [(1, 1, 1)]) = false := by decide +kernel

theorem slice7 : (models3Slice 7).any (hasCover 3) = false := by
  rw [catalogue7,modelData7]
  simp only [List.any_cons, List.any_nil, Bool.or_self, maskNo7_0]
#print axioms catalogue7
#print axioms slice7
end TIR2.CP07.V99
