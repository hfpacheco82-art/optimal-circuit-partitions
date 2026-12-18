import AM13CompressionCatalogue
import AM13KernelLinear
import AM13KernelBridge

open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99
open TIR2.AM13.Kernel
namespace TIR2.AM13.Compression
noncomputable section
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (S : Finset V)

private def flagEquiv : Bool ≃ F where
  toFun := fromBit
  invFun := toBit
  left_inv := by decide
  right_inv := by decide

private def bitsEquiv : Mask ≃ Bits where
  toFun m := (flagEquiv m.1,flagEquiv m.2.1,flagEquiv m.2.2.1,flagEquiv m.2.2.2)
  invFun m := (flagEquiv.symm m.1,flagEquiv.symm m.2.1,flagEquiv.symm m.2.2.1,flagEquiv.symm m.2.2.2)
  left_inv := by rintro ⟨a,b,c,u⟩; simp [flagEquiv.left_inv]
  right_inv := by rintro ⟨a,b,c,u⟩; simp [flagEquiv.right_inv]

private theorem incidence_bitsEquiv : ∀ (m : Mask) (j : Fin 3),
    incidence (bitsEquiv m) j = flagEquiv (flagAt m j) := by decide +kernel

private def portSide (e : E) : InnerEdge G S ⊕ Components G S :=
  if h : ∃ w : OutsidePoint S, w.val ∈ G.ends e then
    .inr (Quot.mk _ (Classical.choose h))
  else
    .inl ⟨e,(mem_inside_iff_endpoints G).mpr (fun v hv => by
      by_contra hv'; exact h ⟨⟨v,hv'⟩,hv⟩)⟩

def physicalModel : Model {v : V // v ∈ S} (InnerEdge G S) (Components G S) :=
  ⟨fun v j => portSide S (L.port v.val j)⟩

theorem internal_used (i : InnerEdge G S) : ∃ v j, (physicalModel L S).port v j = .inl i := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [G.loopless]; decide : 0 < (G.ends i.val).card)
  have hs : v ∈ S := (mem_inside_iff_endpoints G).mp i.property hv
  obtain ⟨p,hp⟩ := port_onto L v i.val ((mem_ports G v i.val).mpr hv)
  refine ⟨⟨v,hs⟩,p,?_⟩
  have H : ¬∃ w : OutsidePoint S, w.val ∈ G.ends i.val := fun ⟨w,hw⟩ =>
    w.property ((mem_inside_iff_endpoints G).mp i.property hw)
  change portSide S (L.port v p) = _
  rw [hp,portSide,dif_neg H]

private theorem flag_model (i : InnerEdge G S → Bool) (c : Components G S → Bool)
    (v : {v : V // v ∈ S}) (j : Fin 3) :
    (physicalModel L S).flag (flagEquiv ∘ i) (flagEquiv ∘ c) v j =
      flagEquiv (edgeOfCoords S i c (L.port v.val j)) := by
  unfold Model.flag physicalModel portSide edgeOfCoords
  dsimp only
  split_ifs <;> rfl

theorem physical_data_kernel (d : CompressedData (G := G) S) :
    touchedCoherent L S d ↔
      (physicalModel L S).Exhaustive (bitsEquiv ∘ d.1) (flagEquiv ∘ d.2) := by
  rw [Model.exhaustive_iff _ _ _ (internal_used L S)]
  constructor
  · intro hd
    let r : OriginalRelations L S :=
      ⟨reconstruct S d,(reconstruct_coherent_iff L S d).mpr hd,reconstruct_onlyStars S d⟩
    let u := extractCoords L S r
    have hu : u.2.1 = d.2 := congrArg Prod.snd (compress_reconstruct L S d hd)
    refine ⟨flagEquiv ∘ u.1,fun v => ?_⟩
    funext j
    change incidence (bitsEquiv (d.1 v)) j = _
    rw [flag_model,incidence_bitsEquiv,← hu]
    apply congrArg flagEquiv
    have H := extract_outside_flag L S r v.val j
    rw [show r.val v.val = d.1 v from by simp [r,reconstruct,v.property]] at H
    exact H.symm
  · rintro ⟨i,hi⟩
    let u : IndepCoords G S := (flagEquiv.symm ∘ i,d.2,fun v => (d.1 v).2.2.1)
    have hR : reconstruct S d = liftCoords L S u := by
      funext v
      by_cases hv : v ∈ S
      · change (if hv : v ∈ S then d.1 ⟨v,hv⟩ else _) = _
        rw [dif_pos hv]
        apply localCoordinates.injective
        apply Prod.ext
        · funext j
          change flagAt (d.1 ⟨v,hv⟩) j = flagAt (liftCoords L S u v) j
          have q := congrFun (hi ⟨v,hv⟩) j
          change incidence (bitsEquiv (d.1 ⟨v,hv⟩)) j = _ at q
          rw [incidence_bitsEquiv] at q
          have eqi : flagEquiv ∘ u.1 = i := funext (fun e => flagEquiv.apply_symm_apply (i e))
          rw [liftCoords_flag]
          apply flagEquiv.injective
          rw [← flag_model L S u.1 u.2.1 ⟨v,hv⟩ j,eqi]
          exact q
        · simp [localCoordinates, liftCoords, hv, u]
      · simp [reconstruct,liftCoords,hv,u]
    exact (reconstruct_coherent_iff L S d).mp (hR ▸ liftCoords_coherent L S u)

theorem physical_kernel_dimension :
    Module.finrank F (physicalModel L S).submodule =
      S.card + (inside G S).card + Fintype.card (Components G S) := by
  classical
  simpa using Model.dimension (physicalModel L S) (internal_used L S)

#print axioms physical_data_kernel
#print axioms physical_kernel_dimension
end
end TIR2.AM13.Compression
