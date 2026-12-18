import WB03WordRead
import WB03Slots
open TIR2.V57.Geometry TIR2.Amigo05.V70
namespace TIR2.CP07.V99.WB03
def readFlag (es : List Edge) (gs : List Group) (x : Nat) (v p : Fin 3) : Bool :=
  let ids := indices (es ++ boundary 3 gs) v
  (encodedFlags 3 es gs x).testBit ids[p.val]!
def serialBits {c : Nat} (m : Fin 3 → Mask) (o : Fin c → Bool) : Fin (12+c) → Bool :=
  fun i => Sum.elim (fun j => let vp : Fin 3 × Fin 4 := finProdFinEquiv.symm j
                              selected (m vp.1) vp.2) o (finSumFinEquiv.symm i)
theorem serial_in {c : Nat} (m : Fin 3 → Mask) (o : Fin c → Bool) (v : Fin 3) (p : Fin 4) :
    serialBits m o (Fin.castAdd c (finProdFinEquiv (v,p))) = selected (m v) p := by
  simp [serialBits,finSumFinEquiv_symm_apply_castAdd]
theorem serial_out {c : Nat} (m : Fin 3 → Mask) (o : Fin c → Bool) (j : Fin c) :
    serialBits m o (Fin.natAdd 12 j) = o j := by simp [serialBits,finSumFinEquiv_symm_apply_natAdd]
private theorem lift_read (f : Fin 3 → Bool) (b : Bool) (i : Fin 4) :
    selected (localCoordinates.symm (f,b)) i =
    xor ((localLift (f 0) (f 1) (f 2)).testBit i) (decide (i.val<3) && b) := by
  let m := localCoordinates.symm (f,b)
  have H := local_encoding_table (f 0) (f 1) (f 2) m
    (congrFun (localCoordinates_flags f b) 0) (congrFun (localCoordinates_flags f b) 1)
    (congrFun (localCoordinates_flags f b) 2) i
  have hc : selected m 2 = b := rfl
  rw [hc,Nat.testBit_xor] at H
  rw [← H]
  congr 1
  cases b <;> fin_cases i <;> decide
def serialLift (es : List Edge) (gs : List Group) (x : Nat) (t : Fin 8) (v : Fin 3) :=
  localCoordinates.symm (readFlag es gs x v,t.val.testBit v)
theorem kernelWord_eq (es : List Edge) (gs : List Group) (x : Nat) (hx : x < 2^(es.length+gs.length)) (t : Fin 8) :
    kernelWord es gs x t =
      slotBits (serialBits (serialLift es gs x t) (fun j : Fin gs.length => x.testBit (es.length+j))) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<12+gs.length
  · let h : Fin (12+gs.length) := ⟨i,hi⟩
    change (kernelWord es gs x t).testBit h = (slotBits _).testBit h
    rw [slotBits_val]
    induction h using Fin.addCases with
    | left j =>
      obtain ⟨⟨v,p⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).surjective j
      rw [serial_in]
      change (kernelWord es gs x t).testBit (p.val+4*v.val) = _
      rw [Nat.add_comm,word_inner,serialLift,lift_read]
      rfl
    | right j =>
      rw [serial_out]
      exact word_outer es gs x t j
  · let j := i-12
    have eq : i=12+j := by dsimp [j]; omega
    rw [eq,word_outer,Nat.testBit_lt_two_pow (hx.trans_le (pow_le_pow_right' (by decide : (1:Nat) ≤ 2)
      (show es.length+gs.length ≤ es.length+j by dsimp [j]; omega)))]
    symm
    apply Nat.testBit_lt_two_pow
    exact (slotBits_bound _).trans_le (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (by omega))
/-- An exact semantic description of the nonzero integer catalogue. Corner
bits are free and reconstructed from the masks; they are absent from the RHS constraints. -/
theorem catalogue_iff (es : List Edge) (gs : List Group) (y : Nat) :
    y ∈ kernelMasks 3 es gs ↔ y ≠ 0 ∧
      ∃ (m : Fin 3 → Mask) (o : Fin gs.length → Bool) (x : Nat), x < 2^(es.length+gs.length) ∧
      (∀ j, o j = x.testBit (es.length+j)) ∧ (∀ v, flagAt (m v) = readFlag es gs x v) ∧
      y = slotBits (serialBits m o) := by
  rw [kernelWord_mem]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,hx,t,ht,rfl⟩
    exact ⟨serialLift es gs x ⟨t,ht⟩,_,x,hx,fun _ => rfl,fun _ => localCoordinates_flags ..,kernelWord_eq es gs x hx ⟨t,ht⟩⟩
  · rintro ⟨m,o,x,hx,ho,hf,rfl⟩
    let t := slotBits (fun v => (m v).2.2.1)
    have ht : t < 8 := slotBits_bound _
    have hm : serialLift es gs x ⟨t,ht⟩ = m := by
      funext v
      apply localCoordinates.injective
      rw [serialLift,Equiv.apply_symm_apply]
      exact Prod.ext (hf v).symm (slotBits_val (fun u => (m u).2.2.1) v)
    exact ⟨x,hx,t,ht,by rw [kernelWord_eq es gs x hx ⟨t,ht⟩,hm,funext ho]⟩
end TIR2.CP07.V99.WB03
