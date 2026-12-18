import CP07V99LocalEncoding
import CP07V99SlotBits
import CP07V99CoverLift
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
noncomputable def port4 (s : Fin 3 ≃ Fin 3) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (extendPort s) (Finite.injective_iff_bijective.mp (extendPort_injective s))
noncomputable def localSlots (s : Fin 3 → Fin 3 ≃ Fin 3) :
    Fin 3 × Fin 4 ≃ Fin 3 × Fin 4 where
  toFun p := (p.1,port4 (s p.1) p.2)
  invFun p := (p.1,(port4 (s p.1)).symm p.2)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp
noncomputable def slots {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Network V E} {S : Finset V} {c : Nat} (a : Fin 3 ≃ {v : V // v∈S})
    (q : Fin c ≃ Components G S) (s : Fin 3 → Fin 3 ≃ Fin 3) :
    Fin (12+c) ≃ CompressedOcc G S :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (finProdFinEquiv.symm.trans
    ((localSlots s).trans (Equiv.prodCongr a (Equiv.refl _)))) q)
theorem slots_in {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Network V E} {S : Finset V} {c : Nat} (a : Fin 3 ≃ {v : V // v∈S})
    (q : Fin c ≃ Components G S) (s : Fin 3 → Fin 3 ≃ Fin 3) (v : Fin 3) (j : Fin 4) :
    slots a q s (Fin.castAdd c (finProdFinEquiv (v,j))) = .inl (a v,extendPort (s v) j) := by
  simp [slots,finSumFinEquiv_symm_apply_castAdd,localSlots,port4]
theorem slots_out {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Network V E} {S : Finset V} {c : Nat} (a : Fin 3 ≃ {v : V // v∈S})
    (q : Fin c ≃ Components G S) (s : Fin 3 → Fin 3 ≃ Fin 3) (j : Fin c) :
    slots a q s (Fin.natAdd 12 j) = .inr (q j) := by
  simp [slots,finSumFinEquiv_symm_apply_natAdd]
end TIR2.CP07.V99.WB03
