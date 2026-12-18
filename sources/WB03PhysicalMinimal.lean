import WB03PhysicalCatalogue
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
private theorem selected_le (m n : Mask) : subMask m n ↔ ∀ i, selected m i = true → selected n i = true := by
  constructor
  · intro h i; fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
  · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (S : Finset V) (a : Fin 3 ≃ {v : V // v∈S})
variable {ps : List Group} (q : Fin ps.length ≃ Components G S)
variable (hq : ∀ j, ps.get j = componentTriple G S a (q j))
local notation "es" => (inner 3 (physicalModelCode G S a))
local notation "σ" => (rowPerm L S a q hq)
noncomputable def encode (d : CompressedData (G := G) S) := slotBits (digitData L S a q hq d)
theorem encode_order (b d : CompressedData (G := G) S) : submask (encode L S a q hq b) (encode L S a q hq d) = true ↔ dataLE S b d := by
  rw [encode,encode,slotBits_subset]
  constructor
  · intro H
    have le (r : CompressedOcc G S) : dataBit S b r = true → dataBit S d r = true := by
      obtain ⟨i,rfl⟩ := (slots a q σ).surjective r
      exact H i
    exact ⟨fun v => (selected_le ..).mpr (fun i => le (.inl (v,i))),fun c => le (.inr c)⟩
  · intro H i
    change dataBit S b _ = true → dataBit S d _ = true
    cases (slots a q σ) i with
    | inl v => exact (selected_le ..).mp (H.1 v.1) v.2
    | inr c => exact H.2 c
theorem encode_injective : Function.Injective (encode L S a q hq) := by
  intro b d h
  have H := slotBits_injective h
  have EQ (r : CompressedOcc G S) : dataBit S b r = dataBit S d r := by
    obtain ⟨i,rfl⟩ := (slots a q σ).surjective r
    exact congrFun H i
  apply Prod.ext
  · funext v
    exact Prod.ext (EQ (.inl (v,0))) (Prod.ext (EQ (.inl (v,1))) (Prod.ext (EQ (.inl (v,2))) (EQ (.inl (v,3)))))
  · exact funext (fun c => EQ (.inr c))
theorem encode_zero : encode L S a q hq (dataZero S) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<12+ps.length
  · let j : Fin (12+ps.length) := ⟨i,h⟩
    change (slotBits _).testBit j = (0:Nat).testBit j
    rw [slotBits_val,Nat.zero_testBit]
    unfold digitData
    cases (slots a q σ) j with
    | inl p => obtain ⟨v,k⟩ := p; fin_cases k <;> rfl
    | inr c => rfl
  · exact (Nat.testBit_lt_two_pow ((slotBits_bound _).trans_le (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (by omega)))).trans (Nat.zero_testBit i).symm
theorem encode_nonzero (d : CompressedData (G := G) S) : encode L S a q hq d ≠ 0 ↔ d ≠ dataZero S := by
  rw [← encode_zero L S a q hq]
  exact (encode_injective L S a q hq).ne_iff
theorem kernel_data (y : Nat) : y ∈ kernelMasks 3 es ps ↔
    ∃ d : CompressedData (G := G) S, touchedCoherent L S d ∧ d ≠ dataZero S ∧ encode L S a q hq d = y := by
  rw [physical_catalogue L S a q hq]
  constructor
  · rintro ⟨hy,r,rfl⟩
    refine ⟨compress L S r,(reconstruct_coherent_iff ..).mp ?_,(encode_nonzero ..).mp hy,rfl⟩
    rw [reconstruct_compress]; exact r.property.1
  · rintro ⟨d,hc,hn,rfl⟩
    exact ⟨(encode_nonzero ..).mpr hn,⟨reconstruct S d,(reconstruct_coherent_iff ..).mpr hc,reconstruct_onlyStars S d⟩,by rw [compress_reconstruct L S d hc]; rfl⟩
theorem physical_minimal (d : CompressedData (G := G) S) :
    encode L S a q hq d ∈ minimalMasks (kernelMasks 3 es ps) ↔ IsLiteralCircuit L (toPointSet (reconstruct S d)) := by
  rw [mem_minimalMasks,literal_compressed_iff]
  constructor
  · rintro ⟨h,hmin⟩
    obtain ⟨b,hb,hn,eq⟩ := (kernel_data L S a q hq _).mp h
    obtain rfl := encode_injective L S a q hq eq
    refine ⟨hb,hn,fun e le hc nz => encode_injective L S a q hq (hmin _ ?_ ((encode_order ..).mpr le))⟩
    exact (kernel_data ..).mpr ⟨e,hc,nz,rfl⟩
  · rintro ⟨hc,hn,hmin⟩
    refine ⟨(kernel_data ..).mpr ⟨d,hc,hn,rfl⟩,?_⟩
    intro z hz hle
    obtain ⟨e,he,hne,rfl⟩ := (kernel_data L S a q hq _).mp hz
    rw [hmin e ((encode_order ..).mp hle) he hne]
end TIR2.CP07.V99.WB03
