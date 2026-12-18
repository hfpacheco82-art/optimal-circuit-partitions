import M07V81TriangleConnected
import M05V70Topology

namespace TIR2.V81.Triangle
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.Amigo04.Topology M05.Core
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : Network V E} (L : Labelling H)

def triBlock (v : V) : Finset (TrVertex V) := Finset.univ.map (inVertex v)

def liftSet (S : Finset V) : Finset (TrVertex V) :=
  Finset.univ.filter (fun u : TrVertex V => u.1 ∈ S ∧ L.port u.1 u.2 ∈ inside H S)

theorem mem_triBlock (v : V) (x : TrVertex V) : x ∈ triBlock v ↔ x.1 = v := by
  rcases x with ⟨w,j⟩
  simp [triBlock,inVertex,Finset.mem_map,Prod.mk.injEq,eq_comm (a:=v)]

theorem inEdge_inside (v : V) (p : Fin 3) : inEdge v p ∈ inside (Tr L) (triBlock v) := by
  apply (mem_inside_iff_endpoints (Tr L)).mpr
  rintro ⟨w,j⟩ hx
  exact (mem_triBlock v _).2 ((in_trEnds_internal L w v j p).1 hx).1

theorem triangle_block_eligible (v : V) : eligible (Tr L) (triBlock v) := by
  refine ⟨⟨(v,0),(mem_triBlock v _).2 rfl⟩,?_,?_⟩
  · intro U hU hU0 hUN
    obtain ⟨⟨x,i⟩,hi⟩ := hU0
    have hx : x=v := (mem_triBlock v _).1 (hU hi)
    subst x
    have hmiss : ∃ y ∈ triBlock v, y ∉ U := by
      by_contra hn
      push_neg at hn
      exact hUN (Finset.Subset.antisymm hU hn)
    obtain ⟨⟨y,j⟩,hy,hj⟩ := hmiss
    have hy' : y=v := (mem_triBlock v _).1 hy
    subst y
    have hij : i ≠ j := by intro hh; subst j; contradiction
    have hThird : ∃ p : Fin 3, i ≠ p ∧ j ≠ p := by
      fin_cases i <;> fin_cases j <;> simp_all <;> decide
    obtain ⟨p,hp,hq⟩ := hThird
    exact ⟨inEdge v p,inEdge_inside L v p,one_end_cut (Tr L) U _
      ((in_trEnds_internal L v v i p).2 ⟨rfl,hp⟩)
      ((in_trEnds_internal L v v j p).2 ⟨rfl,hq⟩) hi hj⟩
  · rintro ⟨x,j⟩ h
    have hx : x=v := (mem_triBlock v _).1 h
    subst x
    have subset :
        ((Finset.univ.erase j).map (inEdge v)) ⊆ inside (Tr L) (triBlock v) ∩ ports (Tr L) (v,j) := by
      intro e he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_inter.mpr ⟨inEdge_inside L v p,
        (mem_ports (Tr L) _ _).mpr ((in_trEnds_internal L v v j p).2
          ⟨rfl,Ne.symm (Finset.mem_erase.mp hp).1⟩)⟩
    have K := Finset.card_le_card subset
    simpa [subdegree,Finset.card_erase_of_mem (Finset.mem_univ j)] using K

def rightEdge : E ↪ TrEdge V E := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

theorem triangle_cut_le_three (v : V) : (cut (Tr L) (triBlock v)).card ≤ 3 := by
  have sub : cut (Tr L) (triBlock v) ⊆ (ports H v).map rightEdge := by
    rintro (⟨w,j⟩|e) h
    · have h' : (triBlock v ∩ (Tr L).ends (Sum.inl (w,j))).card = 1 :=
        (Finset.mem_filter.mp h).2
      by_cases hw : w=v
      · subst w
        have S : (Tr L).ends (Sum.inl (v,j)) ⊆ triBlock v := by
          exact (mem_inside_iff_endpoints (Tr L)).1 (inEdge_inside L v j)
        rw [Finset.inter_eq_right.mpr S,(Tr L).loopless] at h'
        omega
      · obtain ⟨⟨z,k⟩,hz⟩ := Finset.card_pos.mp (by omega : 0 < (triBlock v ∩ (Tr L).ends (Sum.inl (w,j))).card)
        obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hz
        exact (hw (((in_trEnds_internal L z w k j).1 hb).1.symm.trans ((mem_triBlock v _).1 ha))).elim
    · have h' : (triBlock v ∩ (Tr L).ends (Sum.inr e)).card = 1 :=
        (Finset.mem_filter.mp h).2
      obtain ⟨⟨z,k⟩,hz⟩ := Finset.card_pos.mp (by omega : 0 < (triBlock v ∩ (Tr L).ends (Sum.inr e)).card)
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hz
      have hh : z=v := (mem_triBlock v _).1 ha
      subst z
      obtain ⟨x,hx,hxx⟩ := Finset.mem_map.mp hb
      have hy : x=v := congrArg Prod.fst hxx
      exact Finset.mem_map.mpr ⟨e,(mem_ports H _ _).mpr (hy ▸ hx),rfl⟩
  simpa [ports,H.cubic] using Finset.card_le_card sub

theorem triangle_no_unit_symmetric_budget (hn : 6 ≤ Fintype.card V)
    (q : TrVertex V → ℚ) (hb : geomBudget (Tr L) q) :
    (∑ u, q u) ≠ 1 := by
  intro hunit
  have block (v : V) : (1/2:ℚ) ≤ ∑ j : Fin 3, q (v,j) := by
    obtain ⟨a,b,c⟩ := triangle_block_eligible L v
    have h := hb (triBlock v) a b c
    have hs : ((cut (Tr L) (triBlock v)).card:ℚ) ≤ 3 := by exact_mod_cast triangle_cut_le_three L v
    have hm : (∑ u ∈ triBlock v, q u) = ∑ j : Fin 3, q (v,j) := by
      rw [triBlock,Finset.sum_map]
      rfl
    rw [hm] at h
    linarith
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => block v)
  rw [← Fintype.sum_prod_type] at S
  rw [hunit] at S
  have hn' : (6:ℚ) ≤ Fintype.card V := by exact_mod_cast hn
  simp [nsmul_eq_mul] at S
  linarith

#print axioms triangle_no_unit_symmetric_budget
end
end TIR2.V81.Triangle
