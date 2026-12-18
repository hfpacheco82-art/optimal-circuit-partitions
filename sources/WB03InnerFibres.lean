import WB03Positions
import CP07V99InternalEncoding
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99
open private pairPorts_card from CP07V99InternalEncoding
namespace WB03
local instance : BEq Edge := instBEqOfDecidableEq
private theorem code_counts (u v w : Bool) :
    let l := inner 3 (triangleCode u v w)
    (l.count (0,1)=u.toNat) ∧ (l.count (0,2)=v.toNat) ∧ (l.count (1,2)=w.toNat) := by
  cases u <;> cases v <;> cases w <;> decide
noncomputable def innerFibreEquiv
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (S : Finset V) (a : Fin 3 ≃ {v : V // v∈S})
    (i j : Fin 3) (lt : i<j) :
    Positions (inner 3 (physicalModelCode G S a)) (i.val,j.val) ≃
      {e : E // e ∈ ports G (a i).val ∩ ports G (a j).val} :=
  Fintype.equivOfCardEq (by
    classical
    rw [positions_card,Fintype.card_coe,pairPorts_card G S a (ne_of_lt lt)]
    have H := code_counts (adjacentBit G S a 0 1) (adjacentBit G S a 0 2) (adjacentBit G S a 1 2)
    change _ ∧ _ ∧ _ at H
    fin_cases i <;> fin_cases j <;> first | exact (False.elim ((by decide : ¬ _) lt)) | exact H.1 | exact H.2.1 | exact H.2.2)
end WB03
end TIR2.CP07.V99
