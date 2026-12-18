import AM13KernelLinear
import CP07V99Obstruction

namespace TIR2.AM13.Kernel
open TIR2.CP07.V99

def toBit (x : F) : Bool := x = 1

def fromBit (b : Bool) : F := if b then 1 else 0

def flagVector (f0 f1 f2 : Bool) : Fin 3 → F :=
  ![fromBit f0, fromBit f1, fromBit f2]

/-- At each vertex the archived bit is the trio toggle: it must be
translated by f₂ to obtain the manuscript's parameter t. -/
theorem archive_nibble_matches_lift (f0 f1 f2 u : Bool) :
    let n := localLift f0 f1 f2 ^^^ (if u then 7 else 0)
    let b := lift (fromBit (xor u f2)) (flagVector f0 f1 f2)
    (n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3) =
       (toBit b.1, toBit b.2.1, toBit b.2.2.1, toBit b.2.2.2) := by
  cases f0 <;> cases f1 <;> cases f2 <;> cases u <;> decide +kernel

#print axioms archive_nibble_matches_lift
end TIR2.AM13.Kernel
