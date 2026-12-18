import WB03PhysicalFlags
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
def reorder (s : Fin 3 ≃ Fin 3) : Mask ≃ Mask := (permutedCoordinates s).trans localCoordinates.symm
theorem reorder_flags (s : Fin 3 ≃ Fin 3) (m : Mask) (p : Fin 3) :
    flagAt (reorder s m) p = flagAt m (s p) := congrFun (localCoordinates_flags ..) p
theorem reorder_bit (s : Fin 3 ≃ Fin 3) (m : Mask) (j : Fin 4) :
    selected (reorder s m) j = selected m (extendPort s j) := by
  have H := local_encoding_table _ _ _ (reorder s m) (reorder_flags s m 0)
    (reorder_flags s m 1) (reorder_flags s m 2) j
  exact H.symm.trans (local_encoding_relabel s m j)
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (S : Finset V) (a : Fin 3 ≃ {v : V // v∈S})
variable {ps : List Group} (q : Fin ps.length ≃ Components G S)
variable (hq : ∀ j, ps.get j = componentTriple G S a (q j))
local notation "es" => (inner 3 (physicalModelCode G S a))
local notation "σ" => (rowPerm L S a q hq)
noncomputable def digitData (d : CompressedData (G := G) S) : Fin (12+ps.length) → Bool :=
  fun i => dataBit S d ((slots a q σ) i)
theorem digitData_eq (d : CompressedData (G := G) S) :
    digitData L S a q hq d = serialBits (fun v => reorder (σ v) (d.1 (a v))) (fun j => d.2 (q j)) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨⟨v,j⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).surjective i
    rw [digitData,slots_in,serial_in,reorder_bit]
    rfl
  | right j => rw [digitData,slots_out,serial_out]; rfl

theorem physical_catalogue (y : Nat) :
    y ∈ kernelMasks 3 es ps ↔ y ≠ 0 ∧ ∃ r : OriginalRelations L S,
    y = slotBits (digitData L S a q hq (compress L S r)) := by
  rw [catalogue_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨m,o,x,_,ho,hf,rfl⟩
    let physical (v : Fin 3) := (reorder (σ v)).symm (m v)
    let u : IndepCoords G S :=
      (xInner S a x,xOuter S a q x,fun v => (physical (a.symm v)).2.2.1)
    let r := (physicalCoordinatesEquiv L S).symm u
    have HR (v : Fin 3) : r.val (a v).val = physical v := by
      change liftCoords L S u (a v).val = _
      rw [liftCoords,dif_pos (a v).property]
      apply localCoordinates.injective
      rw [localCoordinates.apply_symm_apply]
      apply Prod.ext
      · funext j
        obtain ⟨p,rfl⟩ := (σ v).surjective j
        have h := reorder_flags (σ v) (physical v) p
        rw [show reorder (σ v) (physical v) = m v from (reorder (σ v)).apply_symm_apply _] at h
        exact (read_on_port L S a q hq x v p).symm.trans ((congrFun (hf v) p).symm.trans h)
      · change (physical (a.symm (a v))).2.2.1 = _
        rw [a.symm_apply_apply]
        rfl
    have HC : (compress L S r).2 = u.2.1 := congrArg (fun z : IndepCoords G S => z.2.1)
      ((physicalCoordinatesEquiv L S).apply_symm_apply u)
    refine ⟨r,?_⟩
    rw [digitData_eq]
    apply congrArg slotBits
    apply congrArg₂ serialBits
    · funext v
      change m v = reorder (σ v) (r.val (a v).val)
      rw [HR]; exact ((reorder (σ v)).apply_symm_apply _).symm
    · funext j
      rw [HC,ho]
      change _ = x.testBit ((es).length+(q.symm (q j)).val)
      rw [q.symm_apply_apply]
  · rintro ⟨r,rfl⟩
    let u := extractCoords L S r
    let x := coordWord S a q u.1 u.2.1
    rw [digitData_eq]
    refine ⟨_,_,x,coord_small S a q _ _,?_,?_,rfl⟩
    · intro j
      have H := congrFun (coord_outer S a q u.1 u.2.1) (q j)
      simpa only [xOuter,q.symm_apply_apply] using H.symm
    · intro v
      funext p
      rw [reorder_flags,read_on_port L S a q hq,show xInner S a x = u.1 from coord_inner ..,
        show xOuter S a q x = u.2.1 from coord_outer ..]
      exact (extract_outside_flag L S r _ _).symm
end TIR2.CP07.V99.WB03
