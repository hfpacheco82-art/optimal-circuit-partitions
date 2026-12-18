import WB03EdgeRead
import WB03BoundaryFibres
import Mathlib.Logic.Equiv.Basic
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
def bdKey (ps : List Group) (i : Fin (boundary 3 ps).length) : Fin 3 × Fin ps.length :=
  let e := (boundary 3 ps).get i
  let h := boundary_form ps e (List.get_mem _ _)
  (⟨e.1,h.1⟩,⟨e.2-3,by omega⟩)
theorem bdKey_spec (ps : List Group) (i : Fin (boundary 3 ps).length) (v : Fin 3) (j : Fin ps.length) :
    bdKey ps i = (v,j) ↔ (boundary 3 ps).get i = (v.val,3+j.val) := by
  have H := boundary_form ps _ (List.get_mem (boundary 3 ps) i)
  constructor
  · intro h
    have A := congrArg (fun z : Fin 3 × Fin ps.length => z.1.val) h
    have B := congrArg (fun z : Fin 3 × Fin ps.length => z.2.val) h
    change ((boundary 3 ps).get i).1 = v.val at A
    change ((boundary 3 ps).get i).2 - 3 = j.val at B
    exact Prod.ext A (show ((boundary 3 ps).get i).2 = 3+j.val by omega)
  · intro h
    apply Prod.ext <;> apply Fin.ext
    · exact congrArg Prod.fst h
    · change ((boundary 3 ps).get i).2-3 = j.val
      rw [h]; simp
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (S : Finset V) (a : Fin 3 ≃ {v : V // v∈S})
variable {ps : List Group} (q : Fin ps.length ≃ Components G S)
abbrev CutEdge := {e : E // e ∈ cut G S}
theorem cut_unique (e : CutEdge G S) :
    ∃! k : Fin 3 × Fin ps.length, e.val ∈ componentPorts G S (q k.2) (a k.1).val := by
  have hc : (S ∩ G.ends e.val).card=1 := (Finset.mem_filter.mp e.property).2
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc
  have vs : v ∈ S ∩ G.ends e.val := by rw [hv]; simp
  obtain ⟨hs,he⟩ := Finset.mem_inter.mp vs
  obtain ⟨w,hw,hws⟩ := cut_has_exterior G S e.property
  let u := a.symm ⟨v,hs⟩
  let c : Components G S := Quot.mk _ ⟨w,hws⟩
  let j := q.symm c
  have A : (a u).val=v := by simp [u]
  have B : q j = c := q.apply_symm_apply _
  have hor : e.val ∈ componentCut G S c := by
    exact Finset.mem_filter.mpr ⟨e.property,w,(mem_componentVerts G S c w).mpr ⟨hws,rfl⟩,hw⟩
  refine ⟨(u,j),Finset.mem_inter.mpr ⟨(mem_ports _ _ _).mpr (A ▸ he),B ▸ hor⟩,?_⟩
  rintro ⟨u',j'⟩ h
  obtain ⟨hp,hq⟩ := Finset.mem_inter.mp h
  apply Prod.ext
  · apply a.injective; apply Subtype.ext
    have mem : (a u').val ∈ S ∩ G.ends e.val := Finset.mem_inter.mpr ⟨(a u').property,(mem_ports _ _ _).mp hp⟩
    rw [hv] at mem
    exact (Finset.mem_singleton.mp mem).trans A.symm
  · apply q.injective
    rw [B]
    by_contra hn
    exact Finset.disjoint_left.mp (componentCut_disjoint G S hn) hq hor
noncomputable def cutKey (e : CutEdge G S) := (cut_unique G S a q e).exists.choose
theorem cutKey_spec (e : CutEdge G S) (k : Fin 3 × Fin ps.length) :
    cutKey G S a q e = k ↔ e.val ∈ componentPorts G S (q k.2) (a k.1).val := by
  have H := (cut_unique G S a q e).exists.choose_spec
  exact ⟨fun h => h ▸ H,fun h => (cut_unique G S a q e).unique H h⟩

noncomputable def bdFibre (hq : ∀ j, ps.get j = componentTriple G S a (q j)) (k : Fin 3 × Fin ps.length) :
    {i // bdKey ps i = k} ≃ {e // cutKey G S a q e = k} :=
  (Equiv.subtypeEquivRight (fun i => bdKey_spec ps i k.1 k.2)).trans
    ((boundaryFibreEquiv G S a q hq k.1 k.2).trans
      { toFun := fun e => ⟨⟨e.val,(Finset.mem_filter.mp (Finset.mem_inter.mp e.property).2).1⟩,(cutKey_spec G S a q _ k).mpr e.property⟩
        invFun := fun e => ⟨e.val.val,(cutKey_spec G S a q _ k).mp e.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
noncomputable def boundaryOrder (hq : ∀ j, ps.get j = componentTriple G S a (q j)) :
    Fin (boundary 3 ps).length ≃ CutEdge G S := Equiv.ofFiberEquiv (bdFibre G S a q hq)
theorem boundaryOrder_key (hq : ∀ j, ps.get j = componentTriple G S a (q j)) (i) :
    cutKey G S a q (boundaryOrder G S a q hq i) = bdKey ps i := Equiv.ofFiberEquiv_map _ i
end TIR2.CP07.V99.WB03
