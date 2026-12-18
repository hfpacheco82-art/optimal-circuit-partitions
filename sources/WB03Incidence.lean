import WB03InnerOrder
import WB03BoundaryOrder
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (S : Finset V) (a : Fin 3 ≃ {v : V // v∈S})
variable {ps : List Group} (q : Fin ps.length ≃ Components G S)
variable (hq : ∀ j, ps.get j = componentTriple G S a (q j))
local notation "es" => (inner 3 (physicalModelCode G S a))
local notation "bd" => (boundary 3 ps)
theorem inside_incident (i : Fin (es).length) (v : Fin 3) :
    incident v ((es).get i) = true ↔ (innerOrder G S a i).val ∈ ports G (a v).val := by
  let k := serialKey (physicalModelCode G S a) i
  let e := innerOrder G S a i
  have K : e.val ∈ rawPair G S a k := (physicalKey_spec G S a e k).mp (innerOrder_key G S a i)
  have he : (es).get i = keyEdge k := (serialKey_spec _ i k).mp rfl
  have H := Finset.mem_inter.mp K
  have A := (mem_ports G _ _).mp H.1
  have B := (mem_ports G _ _).mp H.2
  have ne : (a k.val.1).val ≠ (a k.val.2).val := fun h => (ne_of_lt k.property) (a.injective (Subtype.ext h))
  have ends : G.ends e.val = {(a k.val.1).val,(a k.val.2).val} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨A,Finset.singleton_subset_iff.mpr B⟩
    · simp [G.loopless,ne]
  rw [he,mem_ports]
  change _ ↔ (a v).val ∈ G.ends e.val
  rw [ends]; simp only [incident,keyEdge,Bool.or_eq_true,beq_iff_eq,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h|h) <;> first | exact Or.inl (congrArg (fun u => (a u).val) (Fin.ext h.symm)) | exact Or.inr (congrArg (fun u => (a u).val) (Fin.ext h.symm))
  · rintro (h|h)
    · exact Or.inl (congrArg Fin.val (a.injective (Subtype.ext h)).symm)
    · exact Or.inr (congrArg Fin.val (a.injective (Subtype.ext h)).symm)

theorem outside_incident (i : Fin (bd).length) (v : Fin 3) :
    incident v ((bd).get i) = true ↔ (boundaryOrder G S a q hq i).val ∈ ports G (a v).val := by
  let k := bdKey ps i
  let e := boundaryOrder G S a q hq i
  have K := (cutKey_spec G S a q e k).mp (boundaryOrder_key G S a q hq i)
  have he := (bdKey_spec ps i k.1 k.2).mp rfl
  have P := (Finset.mem_inter.mp K).1
  have Q := (Finset.mem_inter.mp K).2
  rw [he]
  have no : 3+k.2.val ≠ v.val := by have := v.isLt; omega
  simp only [incident,Bool.or_eq_true,beq_iff_eq,no,or_false]
  constructor
  · intro h
    exact (Fin.ext h : k.1=v) ▸ P
  · intro h
    have H := (cutKey_spec G S a q e (v,k.2)).mpr (Finset.mem_inter.mpr ⟨h,Q⟩)
    exact congrArg (fun z : Fin 3 × Fin ps.length => z.1.val) ((boundaryOrder_key G S a q hq i).symm.trans H)

def appendOrder (l r : List Edge) : Fin (l++r).length ≃ Fin l.length ⊕ Fin r.length :=
  (finCongr (List.length_append ..)).trans finSumFinEquiv.symm
theorem append_left (l r : List Edge) (i : Fin l.length) :
    (appendOrder l r).symm (.inl i) = ⟨i.val,by simp <;> omega⟩ := rfl
theorem append_right (l r : List Edge) (i : Fin r.length) :
    (appendOrder l r).symm (.inr i) = ⟨l.length+i.val,by simp <;> omega⟩ := rfl
noncomputable def edgeOrder : Fin (es++bd).length ≃ (InnerEdge G S ⊕ CutEdge G S) :=
  (appendOrder es bd).trans (Equiv.sumCongr (innerOrder G S a) (boundaryOrder G S a q hq))
def edgeVal : InnerEdge G S ⊕ CutEdge G S → E := Sum.elim Subtype.val Subtype.val
theorem edgeVal_inj : Function.Injective (edgeVal G S) := by
  rintro (e|e) (f|f) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have eq : e.val=f.val := h
    have H := e.property; have F := f.property
    simp only [inside,cut,Finset.mem_filter,Finset.mem_univ,true_and] at H F
    rw [eq] at H
    omega
  · have eq : e.val=f.val := h
    have H := e.property; have F := f.property
    simp only [inside,cut,Finset.mem_filter,Finset.mem_univ,true_and] at H F
    rw [eq] at H
    omega
  · exact congrArg Sum.inr (Subtype.ext h)
theorem edgeOrder_incident (i : Fin (es++bd).length) (v : Fin 3) :
    incident v ((es++bd).get i) = true ↔ edgeVal G S (edgeOrder G S a q hq i) ∈ ports G (a v).val := by
  obtain ⟨j,rfl⟩ := (appendOrder es bd).symm.surjective i
  simp only [edgeOrder,Equiv.trans_apply,Equiv.apply_symm_apply]
  cases j with
  | inl j =>
    have H := inside_incident G S a j v
    simpa [edgeOrder,edgeVal,append_left,List.get_eq_getElem,List.getElem_append_left,j.isLt] using H
  | inr j =>
    have H := outside_incident G S a q hq j v
    simpa [edgeOrder,edgeVal,append_right,List.get_eq_getElem,List.getElem_append_right] using H
end TIR2.CP07.V99.WB03
