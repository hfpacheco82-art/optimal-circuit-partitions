import CP07V99Check
import CP07V99Cross

namespace TIR2.CP07.V99

/-- Kernel-checked obstruction for the admitted compressed models. -/
theorem compressed_exclusion {es : List Edge} {gs : List Group}
    (hm : (es,gs) ∈ models 3) {as : List Nat} (hl : as.length = 4) :
    ¬ ExactPack (avoidTrios 3 (minimalMasks (kernelMasks 3 es gs))) as
      ((1 <<< (12+gs.length))-1) := by
  intro hp
  have hc : hasCover 3 (es,gs) = true := by
    simpa [hasCover,hl] using cover_of_exactPack hp
  have hh := List.any_eq_true.mpr ⟨(es,gs),hm,hc⟩
  rw [k3_excluded] at hh
  contradiction

theorem k2_control_model : ([(0,1)],[(1,1,0),(1,1,0)]) ∈ models 2 := by decide +kernel

/-- Original compressed positive-control certificate in the same encoding. -/
theorem k2_control_pieces :
    ExactPack
      (avoidTrios 2 (minimalMasks (kernelMasks 2 [(0,1)] [(1,1,0),(1,1,0)])))
      [153,546,324] 1023 := by
  unfold ExactPack
  refine ⟨?_,?_,?_⟩
  · intro a ha
    simp only [List.mem_cons,List.mem_nil_iff,false_or,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms compressed_exclusion
#print axioms k2_control_model
#print axioms k2_control_pieces

end TIR2.CP07.V99
