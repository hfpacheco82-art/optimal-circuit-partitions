import CP07V99Finite
namespace TIR2.CP07.V99
/-- Fixed internal edge signatures for the three marked vertices. -/
def models3Slice (m : Nat) : List (List Edge × List Group) :=
  let es := inner 3 m
  ((outside 9 (vacant 3 es) groups).filter (accepts 3 es)).map (es, ·)
end TIR2.CP07.V99
