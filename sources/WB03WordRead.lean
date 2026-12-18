import WB03KernelRows
import CP07V99SlotBits
namespace TIR2.CP07.V99.WB03
private theorem appendDigit (a b k i : Nat) (h : a<2^k) :
    (a ||| (b <<< k)).testBit i = if i < k then a.testBit i else b.testBit (i-k) := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  split_ifs with hi
  · simp [Nat.not_le.mpr hi]
  · have hh := Nat.testBit_lt_two_pow (h.trans_le (pow_le_pow_right' (by decide : (1:Nat)  ≤  2) (show k  ≤  i by omega)))
    simp [hh,Nat.le_of_not_gt hi]
private theorem shift_or (u v k i : Nat) (hv : v<2^k) :
    ((u <<< k) ||| v).testBit i = if i<k then v.testBit i else u.testBit (i-k) := by
  rw [Nat.or_comm]; apply appendDigit; exact hv
theorem pack_read (out a b c i : Nat) (ha : a<16) (hb : b<16) (hc : c<16) :
    (rowPack out a b c).testBit i =
    if i<4 then a.testBit i else if i<8 then b.testBit (i-4)
    else if i<12 then c.testBit (i-8) else out.testBit (i-12) := by
  change a < 2^4 at ha
  change b < 2^4 at hb
  change c < 2^4 at hc
  unfold rowPack
  rw [Nat.testBit_or,Nat.testBit_or,shift_or _ _ 12 i (by omega),Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases h4 : i<4
  · simp [h4,(show i<8 by omega),(show i<12 by omega),Nat.not_le.mpr h4,(Nat.not_le.mpr (show i < 8 by omega))]
  · have ah : a.testBit i=false := Nat.testBit_lt_two_pow (ha.trans_le (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (show 4 ≤ i by omega)))
    by_cases h8 : i<8
    · simp [h4,h8,(show i<12 by omega),ah,(show 4 ≤ i by omega),Nat.not_le.mpr h8]
    · have bh : b.testBit (i-4)=false := Nat.testBit_lt_two_pow (hb.trans_le (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (show 4 ≤ i-4 by omega)))
      by_cases h12 : i<12
      · simp [h4,h8,h12,ah,bh,(show 8 ≤ i by omega)]
      · have ch : c.testBit (i-8)=false := Nat.testBit_lt_two_pow (hc.trans_le (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (show 4 ≤ i-8 by omega)))
        simp [h4,h8,h12,bh,ch]
theorem word_inner (es : List Edge) (gs : List Group) (x : Nat) (t : Fin 8) (v : Fin 3) (p : Fin 4) :
    (kernelWord es gs x t).testBit (4*v.val+p.val) =
      xor ((rowCode (indices (es ++ boundary 3 gs) v) (encodedFlags 3 es gs x)).testBit p)
        (decide (p.val<3) && t.val.testBit v) := by
  unfold kernelWord
  rw [triToggle_bit,pack_read _ _ _ _ _ (row_lt ..) (row_lt ..) (row_lt ..)]
  fin_cases v <;> fin_cases p <;> rfl
theorem word_outer (es : List Edge) (gs : List Group) (x : Nat) (t : Fin 8) (j : Nat) :
    (kernelWord es gs x t).testBit (12+j) = x.testBit (es.length+j) := by
  unfold kernelWord
  rw [triToggle_bit,pack_read _ _ _ _ _ (row_lt ..) (row_lt ..) (row_lt ..)]
  simp [show ¬12+j<4 by omega,show ¬12+j<8 by omega,show ¬12+j<12 by omega]
end TIR2.CP07.V99.WB03
