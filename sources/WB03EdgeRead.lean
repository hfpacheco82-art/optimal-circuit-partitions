import WB03KernelBits
namespace TIR2.CP07.V99.WB03
theorem inner_flag (m : Nat) (gs : List Group) (x : Nat) (i : Fin (inner 3 m).length) :
    (encodedFlags 3 (inner 3 m) gs x).testBit i = x.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [encodedFlags_spec]
  constructor
  · rintro (⟨_,h⟩|⟨j,_,_,e,he,hv⟩)
    · exact h
    · rw [List.getElem?_append_left i.isLt] at he
      have hh := inner3_endpoints m e (List.mem_of_getElem? he)
      simp [incident] at hv
      omega
  · exact fun h => Or.inl ⟨i.isLt,h⟩
theorem boundary_form (gs : List Group) (e : Edge) (he : e ∈ boundary 3 gs) :
    e.1 < 3 ∧ 3 ≤ e.2 ∧ e.2 < 3+gs.length := by
  obtain ⟨⟨g,i⟩,hi,he⟩ := List.mem_flatMap.mp he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  have hv' : v<3 := by simp [Group.ports,List.mem_replicate] at hv; omega
  have hh := (List.mem_zipIdx hi).2.1
  dsimp at *
  omega
theorem boundary_flag (es : List Edge) (gs : List Group) (x : Nat) (i : Fin (boundary 3 gs).length) :
    (encodedFlags 3 es gs x).testBit (es.length+i.val) =
      x.testBit (es.length+((boundary 3 gs).get i).2-3) := by
  let e := (boundary 3 gs).get i
  have F := boundary_form gs e (List.get_mem _ _)
  have he : (es ++ boundary 3 gs)[es.length+i.val]? = some e := by
    rw [List.getElem?_append_right (by omega)]
    simpa [e] using List.getElem?_eq_getElem (l := boundary 3 gs) i.isLt
  apply Bool.eq_iff_iff.mpr
  rw [encodedFlags_spec]
  constructor
  · rintro (⟨h,_⟩|⟨j,hj,h,x',hx,hv⟩)
    · omega
    · rw [he] at hx
      obtain rfl := Option.some.inj hx
      simp only [incident,Bool.or_eq_true,beq_iff_eq] at hv
      change x.testBit (es.length+e.2-3) = true
      rwa [show es.length+e.2-3=es.length+j by omega]
  · intro h
    refine Or.inr ⟨e.2-3,by omega,?_,e,he,?_⟩
    · change x.testBit (es.length+e.2-3) = true at h
      rwa [show es.length+(e.2-3)=es.length+e.2-3 by omega]
    · simp [incident,show 3+(e.2-3)=e.2 by omega]
end TIR2.CP07.V99.WB03
