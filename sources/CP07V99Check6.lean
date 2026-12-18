import CP07V99Frames

namespace TIR2.CP07.V99
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Catalogue data; equality to the Lean port enumeration is checked below. -/
def modelData6 : List (List Edge × List Group) := [
  ([(0, 2), (1, 2)], [(0, 1, 1), (2, 1, 0)]),
  ([(0, 2), (1, 2)], [(1, 0, 1), (1, 2, 0)]),
  ([(0, 2), (1, 2)], [(1, 1, 0), (1, 1, 1)]),
  ([(0, 2), (1, 2)], [(2, 2, 1)])]

theorem catalogue6 : models3Slice 6 = modelData6 := by decide +kernel

private theorem maskNo6_0 : hasCover 3 ([(0, 2), (1, 2)], [(0, 1, 1), (2, 1, 0)]) = false := by decide +kernel
private theorem maskNo6_1 : hasCover 3 ([(0, 2), (1, 2)], [(1, 0, 1), (1, 2, 0)]) = false := by decide +kernel
private theorem maskNo6_2 : hasCover 3 ([(0, 2), (1, 2)], [(1, 1, 0), (1, 1, 1)]) = false := by decide +kernel
private theorem maskNo6_3 : hasCover 3 ([(0, 2), (1, 2)], [(2, 2, 1)]) = false := by decide +kernel

theorem slice6 : (models3Slice 6).any (hasCover 3) = false := by
  rw [catalogue6,modelData6]
  simp only [List.any_cons, List.any_nil, Bool.or_self, maskNo6_0, maskNo6_1, maskNo6_2, maskNo6_3]
#print axioms catalogue6
#print axioms slice6
end TIR2.CP07.V99
