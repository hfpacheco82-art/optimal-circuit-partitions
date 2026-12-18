import V57Ports

open scoped symmDiff

namespace TIR2.V57.Geometry

variable {V E : Type*} [DecidableEq E] (G : CubicPorts V E)

private theorem xor_cycle {A B C : Finset E} (h : A ∆ B = C) :
    B ∆ C = A ∧ A ∆ C = B := by
  constructor <;> ext x <;>
    have H := congrArg (fun S : Finset E => x ∈ S) h <;>
    simp only [Finset.mem_symmDiff] at H ⊢ <;> tauto

private theorem subset_xor {A B S : Finset E} (hA : A ⊆ S) (hB : B ⊆ S) : A ∆ B ⊆ S := by
  intro x hx
  rcases Finset.mem_symmDiff.mp hx with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact hA hl
  · exact hB hl

theorem three_corners {x y z : V} {A B C : Finset E}
    (hA : Corner G x A) (hB : Corner G y B) (hC : Corner G z C)
    (h : A ∆ B = C) :
    (x = y ∧ x = z) ∨
      (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Adj G x y ∧ Adj G x z ∧ Adj G y z ∧
        (A∩B).card = 1 ∧ (A∩C).card = 1 ∧ (B∩C).card = 1) := by
  classical
  obtain ⟨hbc,hac⟩ := xor_cycle h
  by_cases hxy : x = y
  · subst y
    have H := subset_xor hA.2 hB.2
    rw [h] at H
    exact Or.inl ⟨rfl,(two_ports_unique G z x C hC.1 hC.2 H).symm⟩
  by_cases hxz : x = z
  · subst z
    have H := subset_xor hA.2 hC.2
    rw [hac] at H
    exact False.elim (hxy (two_ports_unique G x y B hB.1 H hB.2))
  by_cases hyz : y = z
  · subst z
    have H := subset_xor hB.2 hC.2
    rw [hbc] at H
    exact False.elim (hxy (two_ports_unique G x y A hA.1 hA.2 H))
  have cardXY := symmDiff_card A B
  have cardXZ := symmDiff_card A C
  have cardYZ := symmDiff_card B C
  rw [h,hA.1,hB.1,hC.1] at cardXY
  rw [hac,hA.1,hB.1,hC.1] at cardXZ
  rw [hbc,hA.1,hB.1,hC.1] at cardYZ
  have qXY : (A∩B).card = 1 := by omega
  have qXZ : (A∩C).card = 1 := by omega
  have qYZ : (B∩C).card = 1 := by omega
  have shared {S T : Finset E} {s t : V} (hs : S ⊆ G.ports s) (ht : T ⊆ G.ports t)
      (hc : (S∩T).card = 1) : Adj G s t := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < (S∩T).card)
    exact ⟨e,hs (Finset.mem_inter.mp he).1, ht (Finset.mem_inter.mp he).2⟩
  exact Or.inr ⟨hxy,hxz,hyz,shared hA.2 hB.2 qXY,shared hA.2 hC.2 qXZ,
    shared hB.2 hC.2 qYZ,qXY,qXZ,qYZ⟩

theorem canonical_interface_flag (a : V) {e : E} (he : e ∈ G.ports a) :
    G.ports a ∆ (G.ports a).erase e = {e} := by
  ext j
  simp only [Finset.mem_symmDiff,Finset.mem_erase,Finset.mem_singleton]
  constructor
  · tauto
  · intro hj
    subst j
    simp [he]

end TIR2.V57.Geometry

#print axioms TIR2.V57.Geometry.three_corners
#print axioms TIR2.V57.Geometry.canonical_interface_flag
