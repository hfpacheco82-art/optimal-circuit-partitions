import WB03KernelBits
import WB03PortCoordinates
namespace TIR2.CP07.V99.WB03
def rowCode (l : List Nat) (f : Nat) :=
  localLift (f.testBit l[0]!) (f.testBit l[1]!) (f.testBit l[2]!)
def rowPack (outs r0 r1 r2 : Nat) :=
  (((outs <<< 12) ||| r0) ||| (r1 <<< 4)) ||| (r2 <<< 8)
def triToggle (t b : Nat) :=
  (selectBits t [7,112,1792]).foldl (· ^^^ ·) b
def kernelWord (es : List Edge) (gs : List Group) (x t : Nat) :=
  let allE := es ++ boundary 3 gs
  let f := encodedFlags 3 es gs x
  let r := fun v => rowCode (indices allE v) f
  triToggle t (rowPack (x >>> es.length) (r 0) (r 1) (r 2))
theorem kernelWord_mem (es : List Edge) (gs : List Group) (y : Nat) :
    y ∈ kernelMasks 3 es gs ↔ y ≠ 0 ∧
      ∃ x < 2^(es.length+gs.length), ∃ t < 8, y = kernelWord es gs x t := by
  change y ∈ ((List.range _).flatMap fun x => (List.range 8).filterMap fun t =>
      if kernelWord es gs x t = 0 then none else some (kernelWord es gs x t)) ↔ _
  simp only [List.mem_flatMap,List.mem_range,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,t,ht,h⟩
    split at h
    · contradiction
    · obtain rfl := Option.some.inj h
      exact ⟨by assumption,x,hx,t,ht,rfl⟩
  · rintro ⟨hy,x,hx,t,ht,rfl⟩
    exact ⟨x,hx,t,ht,by simp [hy]⟩
theorem row_lt (l : List Nat) (f : Nat) : rowCode l f < 16 := by
  have H : ∀ a b c : Bool, localLift a b c < 16 := by decide
  apply H

theorem triToggle_bit (t : Fin 8) (b i : Nat) :
    (triToggle t b).testBit i = xor (b.testBit i)
      (decide (i<12 ∧ i%4<3) && t.val.testBit (i/4)) := by
  have eqv : triToggle t b = b ^^^ triToggle t 0 := by
    have aux (ls : List Nat) (a c : Nat) :
        ls.foldl (· ^^^ ·) (a ^^^ c) = a ^^^ ls.foldl (· ^^^ ·) c := by
      induction ls generalizing c with
      | nil => rfl
      | cons j js ih => simpa only [List.foldl_cons,Nat.xor_assoc] using ih (c ^^^ j)
    simpa [triToggle] using aux (selectBits t [7,112,1792]) b 0
  rw [eqv,Nat.testBit_xor]
  congr 1
  by_cases hi : i < 12
  · have H : ∀ u : Fin 8, ∀ j : Fin 12, (triToggle u 0).testBit j =
        (decide (j.val<12 ∧ j.val%4<3) && u.val.testBit (j.val/4)) := by decide
    exact H t ⟨i,hi⟩
  · have H : ∀ u : Fin 8, triToggle u 0 < 2^12 := by decide
    rw [Nat.testBit_lt_two_pow ((H t).trans_le (pow_le_pow_right' (by decide : (1:Nat)≤2) (by omega)))]
    simp [hi]
end TIR2.CP07.V99.WB03
