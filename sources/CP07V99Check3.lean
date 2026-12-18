import CP07V99Frames

namespace TIR2.CP07.V99
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Catalogue data; equality to the Lean port enumeration is checked below. -/
def modelData3 : List (List Edge × List Group) := [
  ([(0, 1), (0, 2)], [(0, 1, 1), (1, 1, 1)]),
  ([(0, 1), (0, 2)], [(0, 1, 2), (1, 1, 0)]),
  ([(0, 1), (0, 2)], [(0, 2, 1), (1, 0, 1)]),
  ([(0, 1), (0, 2)], [(1, 2, 2)])]

theorem catalogue3 : models3Slice 3 = modelData3 := by decide +kernel

private theorem maskNo3_0 : hasCover 3 ([(0, 1), (0, 2)], [(0, 1, 1), (1, 1, 1)]) = false := by decide +kernel
private theorem maskNo3_1 : hasCover 3 ([(0, 1), (0, 2)], [(0, 1, 2), (1, 1, 0)]) = false := by decide +kernel
private theorem maskNo3_2 : hasCover 3 ([(0, 1), (0, 2)], [(0, 2, 1), (1, 0, 1)]) = false := by decide +kernel
private theorem maskNo3_3 : hasCover 3 ([(0, 1), (0, 2)], [(1, 2, 2)]) = false := by decide +kernel

theorem slice3 : (models3Slice 3).any (hasCover 3) = false := by
  rw [catalogue3,modelData3]
  simp only [List.any_cons, List.any_nil, Bool.or_self, maskNo3_0, maskNo3_1, maskNo3_2, maskNo3_3]
#print axioms catalogue3
#print axioms slice3
end TIR2.CP07.V99
