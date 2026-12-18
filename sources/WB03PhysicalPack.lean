import WB03PhysicalMinimal
import CP07V99PackEncoding
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (S : Finset V) (a : Fin 3 ≃ {v : V // v∈S})
variable {ps : List Group} (q : Fin ps.length ≃ Components G S)
variable (hq : ∀ j, ps.get j = componentTriple G S a (q j))
local notation "es" => (inner 3 (physicalModelCode G S a))
local notation "σ" => (rowPerm L S a q hq)
def trioData (v : Fin 3) : CompressedData (G := G) S :=
  (fun w => if w = a v then cornerTrio else zeroMask,fun _ => false)
theorem trio_reconstruct (v : Fin 3) : reconstruct S (trioData (G := G) S a v) = singleTrio (a v).val := by
  funext w
  by_cases hw : w ∈ S
  · simp [reconstruct,trioData,singleTrio,hw,Subtype.ext_iff]
  · have ne : w ≠ (a v).val := fun e => hw (e ▸ (a v).property)
    simp [reconstruct,trioData,singleTrio,starMask,zeroMask,hw,ne]
theorem trio_code (v : Fin 3) : encode L S a q hq (trioData S a v) = (7 <<< (4*v.val)) := by
  have sm : ∀ u : Fin 3, 7 <<< (4*u.val) < 2^12 := by decide
  have H := Nat.lt_of_lt_of_le (sm v) (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (Nat.le_add_right 12 ps.length))
  rw [← slotBits_roundtrip H]
  apply congrArg slotBits
  funext i
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨⟨u,j⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).surjective i
    rw [digitData,slots_in]
    change selected (if a u = a v then cornerTrio else zeroMask) (extendPort (σ u) j) = _
    have ht : ∀ u v : Fin 3, ∀ j : Fin 4,
      (7 <<< (4*v.val)).testBit (j.val+4*u.val) = (decide (u=v) && decide (j.val<3)) := by decide
    rw [show (Fin.castAdd ps.length (finProdFinEquiv (u,j))).val = j.val+4*u.val by rfl,ht]
    by_cases huv : u=v
    · subst v
      simp only [if_pos rfl,decide_true,Bool.true_and]
      by_cases hj : j.val<3
      · simp only [extendPort,dif_pos hj,decide_true]
        generalize σ u ⟨j.val,hj⟩ = h
        fin_cases h <;> simp [selected,cornerTrio,hj]
      · simp [extendPort,hj,cornerTrio,selected]
    · simp [huv,a.injective.ne huv,zeroMask,selected]
  | right j =>
    rw [digitData,slots_out]
    change false = (7 <<< (4*v.val)).testBit (12+j.val)
    exact (Nat.testBit_lt_two_pow ((sm v).trans_le (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (Nat.le_add_right 12 j.val)))).symm

theorem physical_filter (d : CompressedData (G := G) S) :
    encode L S a q hq d ∈ avoidTrios 3 (minimalMasks (kernelMasks 3 es ps)) ↔
    IsLiteralCircuit L (toPointSet (reconstruct S d)) ∧ ∀ v : Fin 3, reconstruct S d ≠ singleTrio (a v).val := by
  rw [mem_avoidTrios,physical_minimal]
  apply and_congr_right
  intro hc
  constructor
  · intro hn v he
    have H := (literal_compressed_iff L S d).mp hc
    have T : touchedCoherent L S (trioData S a v) := (reconstruct_coherent_iff ..).mp (by
      rw [trio_reconstruct]; exact (singleTrio_minimal L _).1)
    have E : d = trioData S a v := by
      have hh := he.trans (trio_reconstruct (G := G) S a v).symm
      exact congrArg Subtype.val ((relationEquiv L S).symm.injective (Subtype.ext hh) :
        (⟨d,H.1⟩ : {b // touchedCoherent L S b}) = ⟨_,T⟩)
    exact hn v v.isLt (E ▸ trio_code L S a q hq v)
  · intro hn i hi he
    let v : Fin 3 := ⟨i,hi⟩
    have E : d = trioData S a v := encode_injective L S a q hq (he.trans (trio_code L S a q hq v).symm)
    exact hn v (E ▸ trio_reconstruct (G := G) S a v)

/-- Full physical exclusion for three selected vertices, without numerical premises. -/
theorem physical_four_excluded (conn : DeleteConnected G)
    (d : Fin 4 → CompressedData (G := G) S)
    (hc : ∀ j, IsLiteralCircuit L (toPointSet (reconstruct S (d j))))
    (ht : ∀ j (v : Fin 3), reconstruct S (d j) ≠ singleTrio (a v).val) :
    ¬ (∀ p : PhysicalOcc S, ∃! j, p.val ∈ toPointSet (reconstruct S (d j))) := by
  obtain ⟨gs,q',hq',hm⟩ := physical_models G S conn a
  let z := fun j => encode L S a q' hq' (d j)
  exact physical_pack_exclusion_via_slots S hm (slots a q' (rowPerm L S a q' hq')) d z
    (fun _ => slotBits_bound _) (fun _ _ => slotBits_val _ _)
    (fun j => ⟨(physical_filter L S a q' hq' _).mpr ⟨hc j,ht j⟩,
      (encode_nonzero ..).mpr ((literal_compressed_iff ..).mp (hc j)).2.1⟩)
end TIR2.CP07.V99.WB03
