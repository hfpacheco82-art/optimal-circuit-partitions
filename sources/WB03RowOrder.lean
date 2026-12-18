import WB03Incidence
import WB03Catalogue
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
def posIndex (l : List Edge) (v : Nat) (p : Fin (indices l v).length) : Fin l.length :=
  let n := (indices l v).get p
  let h := ((indices_spec l v n).mp (List.get_mem _ p)).choose_spec.1
  ⟨n,(List.getElem?_eq_some_iff.mp h).1⟩
theorem pos_incident (l : List Edge) (v : Nat) (p : Fin (indices l v).length) :
    incident v (l.get (posIndex l v p)) = true := by
  obtain ⟨e,h,hi⟩ := (indices_spec ..).mp (List.get_mem _ p)
  have he := (List.getElem?_eq_some_iff.mp h).2
  exact (congrArg (incident v) he).trans hi
theorem pos_injective (l : List Edge) (v : Nat) : Function.Injective (posIndex l v) := by
  intro i j h
  have H : ((l.zipIdx).map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range' _
  have sub : List.Sublist (indices l v) (l.zipIdx.map Prod.snd) := List.Sublist.map _ List.filter_sublist
  exact (H.sublist sub).get_inj_iff.mp (congrArg Fin.val h)
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (S : Finset V) (a : Fin 3 ≃ {v : V // v∈S})
variable {ps : List Group} (q : Fin ps.length ≃ Components G S)
variable (hq : ∀ j, ps.get j = componentTriple G S a (q j))
local notation "allE" => (inner 3 (physicalModelCode G S a) ++ boundary 3 ps)
noncomputable def portsEquiv (v : V) : Fin 3 ≃ {e // e ∈ ports G v} :=
  Equiv.ofBijective (fun p => ⟨L.port v p,port_mem L v p⟩)
    ⟨fun _ _ h => (L.port v).injective (congrArg Subtype.val h),
     fun e => by obtain ⟨p,h⟩ := port_onto L v e.val e.property; exact ⟨p,Subtype.ext h⟩⟩
noncomputable def rowEdge (v : Fin 3) (p : Fin (indices allE v).length) :
    {e // e ∈ ports G (a v).val} :=
  ⟨_,(edgeOrder_incident G S a q hq _ v).mp (pos_incident allE v p)⟩
theorem row_bijective (v : Fin 3) : Function.Bijective (rowEdge S a q hq v) := by
  constructor
  · intro p r h
    apply pos_injective allE v
    apply (edgeOrder G S a q hq).injective
    exact edgeVal_inj G S (congrArg Subtype.val h)
  · intro e
    obtain ⟨w,hw⟩ : ∃ w : InnerEdge G S ⊕ CutEdge G S, edgeVal G S w = e.val := by
      rcases internal_or_cut G S _ (a v).property e.val e.property with h|h
      · exact ⟨.inl ⟨_,h⟩,rfl⟩
      · exact ⟨.inr ⟨_,h⟩,rfl⟩
    let i := (edgeOrder G S a q hq).symm w
    have H : edgeVal G S (edgeOrder G S a q hq i) = e.val := by simp [i,hw]
    have I := (edgeOrder_incident G S a q hq i v).mpr (H ▸ e.property)
    obtain ⟨p,hp⟩ := List.mem_iff_get.mp ((indices_spec allE v i).mpr
      ⟨_,List.getElem?_eq_getElem i.isLt,I⟩)
    have E : posIndex allE v p = i := Fin.ext hp
    exact ⟨p,Subtype.ext (by change edgeVal G S (edgeOrder G S a q hq (posIndex allE v p)) = e.val; rwa [E])⟩
noncomputable def rowPermRaw (v : Fin 3) :
    Fin (indices allE v).length ≃ Fin 3 :=
  (Equiv.ofBijective _ (row_bijective S a q hq v)).trans (portsEquiv L (a v).val).symm
include L q hq in
theorem row_length (v : Fin 3) : (indices allE v).length = 3 := by
  simpa using Fintype.card_congr (rowPermRaw L S a q hq v)
noncomputable def rowPerm (v : Fin 3) : Fin 3 ≃ Fin 3 :=
  (finCongr (row_length L S a q hq v).symm).trans (rowPermRaw L S a q hq v)
theorem port_number (v p : Fin 3) :
    L.port (a v).val (rowPerm L S a q hq v p) =
      edgeVal G S (edgeOrder G S a q hq (posIndex allE v (Fin.cast (row_length L S a q hq v).symm p))) := by
  let j := Fin.cast (row_length L S a q hq v).symm p
  exact congrArg Subtype.val ((portsEquiv L (a v).val).apply_symm_apply (rowEdge S a q hq v j))
end TIR2.CP07.V99.WB03
