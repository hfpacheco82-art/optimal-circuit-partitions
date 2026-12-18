import CP07V99Check0
import CP07V99Check1
import CP07V99Check2
import CP07V99Check3
import CP07V99Check4
import CP07V99Check5
import CP07V99Check6
import CP07V99Check7

namespace TIR2.CP07.V99
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem k2_count : (models 2).length = 6 := by decide +kernel

theorem models3_eq_slices :
  models 3 = models3Slice 0 ++ models3Slice 1 ++ models3Slice 2 ++ models3Slice 3 ++
    models3Slice 4 ++ models3Slice 5 ++ models3Slice 6 ++ models3Slice 7 := by
  unfold models
  rw [show 2^(possibleEdges 3).length = 8 by decide]
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  change [0,1,2,3,4,5,6,7].flatMap models3Slice = _
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

theorem k3_count : (models 3).length = 106 := by
  rw [models3_eq_slices,catalogue0,catalogue1,catalogue2,catalogue3,catalogue4,catalogue5,catalogue6,catalogue7]
  decide

theorem k3_excluded : (models 3).any (hasCover 3) = false := by
  rw [models3_eq_slices]
  simp only [List.any_append,slice0,slice1,slice2,slice3,slice4,slice5,slice6,slice7,Bool.or_self]

#print axioms k2_count
#print axioms k3_count
#print axioms k3_excluded
end TIR2.CP07.V99
