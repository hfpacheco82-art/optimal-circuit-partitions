import CP07V99Frames

namespace TIR2.CP07.V99
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Catalogue data; equality to the Lean port enumeration is checked below. -/
def modelData5 : List (List Edge × List Group) := [
  ([(0, 1), (1, 2)], [(0, 1, 1), (2, 0, 1)]),
  ([(0, 1), (1, 2)], [(1, 0, 1), (1, 1, 1)]),
  ([(0, 1), (1, 2)], [(1, 0, 2), (1, 1, 0)]),
  ([(0, 1), (1, 2)], [(2, 1, 2)])]

theorem catalogue5 : models3Slice 5 = modelData5 := by decide +kernel

private theorem maskNo5_0 : hasCover 3 ([(0, 1), (1, 2)], [(0, 1, 1), (2, 0, 1)]) = false := by decide +kernel
private theorem maskNo5_1 : hasCover 3 ([(0, 1), (1, 2)], [(1, 0, 1), (1, 1, 1)]) = false := by decide +kernel
private theorem maskNo5_2 : hasCover 3 ([(0, 1), (1, 2)], [(1, 0, 2), (1, 1, 0)]) = false := by decide +kernel
private theorem maskNo5_3 : hasCover 3 ([(0, 1), (1, 2)], [(2, 1, 2)]) = false := by decide +kernel

theorem slice5 : (models3Slice 5).any (hasCover 3) = false := by
  rw [catalogue5,modelData5]
  simp only [List.any_cons, List.any_nil, Bool.or_self, maskNo5_0, maskNo5_1, maskNo5_2, maskNo5_3]
#print axioms catalogue5
#print axioms slice5
end TIR2.CP07.V99
