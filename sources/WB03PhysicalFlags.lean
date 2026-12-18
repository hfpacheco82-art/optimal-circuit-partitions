import WB03RowOrder
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (S : Finset V) (a : Fin 3 ≃ {v : V // v∈S})
variable {ps : List Group} (q : Fin ps.length ≃ Components G S)
variable (hq : ∀ j, ps.get j = componentTriple G S a (q j))
local notation "es" => (inner 3 (physicalModelCode G S a))
local notation "bd" => (boundary 3 ps)
noncomputable def xInner (x : Nat) (e : InnerEdge G S) := x.testBit ((innerOrder G S a).symm e)
noncomputable def xOuter (x : Nat) (c : Components G S) := x.testBit ((es).length+(q.symm c).val)
noncomputable def coordWord (i : InnerEdge G S → Bool) (o : Components G S → Bool) : Nat :=
  slotBits (Fin.addCases (fun j => i (innerOrder G S a j)) (fun k => o (q k)))
theorem coord_small (i o) : coordWord S a q i o < 2^((es).length+ps.length) := slotBits_bound _
theorem coord_inner (i o) : xInner S a (coordWord S a q i o) = i := by
  funext e
  let j := (innerOrder G S a).symm e
  change (slotBits _).testBit (Fin.castAdd ps.length j) = i e
  rw [slotBits_val,Fin.addCases_left]
  simp [j]
theorem coord_outer (i o) : xOuter S a q (coordWord S a q i o) = o := by
  funext c
  let j := q.symm c
  change (slotBits _).testBit (Fin.natAdd (es).length j) = o c
  rw [slotBits_val,Fin.addCases_right]
  simp [j]
theorem physicalFlags (x : Nat) (r : Fin (es++bd).length) :
    (encodedFlags 3 es ps x).testBit r =
    edgeOfCoords S (xInner S a x) (xOuter S a q x)
      (edgeVal G S (edgeOrder G S a q hq r)) := by
  obtain ⟨j,rfl⟩ := (appendOrder es bd).symm.surjective r
  simp only [edgeOrder,Equiv.trans_apply,Equiv.apply_symm_apply]
  cases j with
  | inl j =>
    change (encodedFlags 3 es ps x).testBit j = edgeOfCoords S _ _ (innerOrder G S a j).val
    rw [inner_flag,edgeOfCoords_inside]
    simp [xInner]
  | inr j =>
    let e := boundaryOrder G S a q hq j
    let k := bdKey ps j
    have H := (cutKey_spec G S a q e k).mp (boundaryOrder_key G S a q hq j)
    obtain ⟨w,hw,hwe⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp H).2).2
    obtain ⟨hs,hc⟩ := (mem_componentVerts G S _ w).mp hw
    change (encodedFlags 3 es ps x).testBit ((es).length+j.val) = edgeOfCoords S _ _ e.val
    rw [boundary_flag,edgeOfCoords_outside S _ _ e.val ⟨w,hs⟩ hwe,hc]
    simp only [xOuter,Equiv.symm_apply_apply]
    have F := boundary_form ps ((bd).get j) (List.get_mem _ _)
    change x.testBit ((es).length+((bd).get j).2-3) = x.testBit ((es).length+(((bd).get j).2-3))
    congr 1; omega

theorem read_on_port (x : Nat) (v p : Fin 3) :
    readFlag es ps x v p = edgeOfCoords S (xInner S a x) (xOuter S a q x)
      (L.port (a v).val (rowPerm L S a q hq v p)) := by
  let j := Fin.cast (row_length L S a q hq v).symm p
  have H := physicalFlags S a q hq x (posIndex (es++bd) v j)
  rw [port_number]
  unfold readFlag
  dsimp only
  rw [getElem!_pos (indices (es++bd) v) p.val (show p.val < (indices (es++bd) v).length by rw [row_length L S a q hq]; exact p.isLt)]
  exact H
end TIR2.CP07.V99.WB03
