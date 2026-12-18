import CP07V99CoverLift
import CP07V99Obstruction

namespace TIR2.CP07.V99

/-- A bijective slot encoding transports an exclusive covering to the exact
disjoint integer pack checked by the v99 verifier. -/
theorem exactPack_of_slots {Q : Type*} {n k : Nat} (e : Fin n ≃ Q)
    (b : Fin k → Q → Bool) (z : Fin k → Nat) (xs : List Nat)
    (hsmall : ∀ j, z j < 2^n)
    (hbit : ∀ j (i : Fin n), (z j).testBit i = b j (e i))
    (hcover : ∀ q, ∃! j, b j q = true)
    (hmem : ∀ j, z j ∈ xs ∧ z j ≠ 0) :
    ExactPack xs (List.ofFn z) ((1 <<< n)-1) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hmem j
  · rw [List.pairwise_ofFn]
    intro x y hxy
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_cases h : i < n
    · let j : Fin n := ⟨i,h⟩
      change (z x).testBit j = false ∨ (z y).testBit j = false
      rw [hbit,hbit]
      classical
      by_contra! H
      obtain ⟨w,_,hw⟩ := hcover (e j)
      have A : x = w := hw x (by simpa using H.1)
      have B : y = w := hw y (by simpa using H.2)
      exact (ne_of_lt hxy) (A.trans B.symm)
    · exact Or.inl (Nat.testBit_lt_two_pow ((hsmall x).trans_le
        (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (by omega))))
  · rw [Nat.shiftLeft_eq,one_mul]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h : i < n
    · simp only [h,decide_true,testBit_joinMasks,List.mem_ofFn]
      let j : Fin n := ⟨i,h⟩
      obtain ⟨t,ht,_⟩ := hcover (e j)
      exact ⟨z t,⟨t,rfl⟩,(hbit t j).trans ht⟩
    · simp only [h,decide_false]
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨a,ha,hj⟩ := (testBit_joinMasks (List.ofFn z) i).mp hh
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      rw [Nat.testBit_lt_two_pow ((hsmall j).trans_le
        (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (by omega)))] at hj
      contradiction

open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

theorem physical_pack_exclusion_via_slots
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Network V E} (S : Finset V)
    {es : List Edge} {gs : List Group}
    (hm : (es,gs) ∈ models 3) (e : Fin (12+gs.length) ≃ CompressedOcc G S)
    (d : Fin 4 → CompressedData (G := G) S) (z : Fin 4 → Nat)
    (hsmall : ∀ j, z j < 2^(12+gs.length))
    (hbit : ∀ j (i : Fin (12+gs.length)), (z j).testBit i = dataBit S (d j) (e i))
    (hmem : ∀ j, z j ∈ avoidTrios 3 (minimalMasks (kernelMasks 3 es gs)) ∧ z j ≠ 0) :
    ¬ (∀ p : PhysicalOcc S, ∃! j, p.val ∈ toPointSet (reconstruct S (d j))) := by
  intro hc
  have H := exactPack_of_slots e (fun j => dataBit S (d j)) z _ hsmall hbit
    ((partition_iff S d).mp hc) hmem
  exact compressed_exclusion hm (by simp : (List.ofFn z).length = 4) H

#print axioms exactPack_of_slots
#print axioms physical_pack_exclusion_via_slots
end TIR2.CP07.V99
