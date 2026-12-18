import M07V81TriangleFaceRows
import M07V81TriangleMass

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72 M06.Bridge
namespace TIR2.V81.Triangle
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : Network V E} (L : Labelling H)

theorem mem_liftSet_iff (S : Finset V) (v : V) (j : Fin 3) :
    (v,j) ∈ liftSet L S ↔ v ∈ S ∧ L.port v j ∈ inside H S := by simp [liftSet]

theorem ext_inside_lift_iff (S : Finset V) (e : E) :
    Sum.inr e ∈ inside (Tr L) (liftSet L S) ↔ e ∈ inside H S := by
  rw [mem_inside_iff_endpoints,mem_inside_iff_endpoints]
  change ((H.ends e).map (outVertex L e)) ⊆ liftSet L S ↔ H.ends e ⊆ S
  constructor
  · intro h v hv
    have hX := h (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
    exact ((mem_liftSet_iff L S v (extIndex L v e)).mp hX).1
  · intro h u hu
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hu
    change (w,extIndex L w e) ∈ liftSet L S
    exact (mem_liftSet_iff L S w _).mpr ⟨h hw,by
      rw [extIndex_spec L w e hw]
      exact (mem_inside_iff_endpoints H).mpr h⟩

theorem ext_not_inside_block (v w : V) (e : E) :
    Sum.inr e ∉ inside (Tr L) (triBlock w) := by
  intro hi
  have he := (mem_inside_iff_endpoints (Tr L)).mp hi
  obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp (H.loopless e)
  have hl (x : V) (hx : x ∈ H.ends e) : x=w := by
    have h := he (show outVertex L e x ∈ (Tr L).ends (Sum.inr e) from
      Finset.mem_map.mpr ⟨x,hx,rfl⟩)
    exact (mem_triBlock w (outVertex L e x)).mp h
  exact hab ((hl a (by simp [heq])).trans (hl b (by simp [heq])).symm)

theorem internal_pair_ends (v : V) (p j k : Fin 3)
    (hpj : p ≠ j) (hpk : p ≠ k) (hjk : j ≠ k) :
    (Tr L).ends (Sum.inl (v,k)) = {(v,p),(v,j)} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨(in_trEnds_internal L v v p k).mpr ⟨rfl,hpk⟩,
      Finset.singleton_subset_iff.mpr ((in_trEnds_internal L v v j k).mpr ⟨rfl,hjk⟩)⟩
  · rw [(Tr L).loopless]
    simp [hpj]

theorem distinct_ports_if_omitted (S : Finset V) (hs : eligible H S) (v : V)
    (hv : v ∈ S) (p j : Fin 3) (hne : p ≠ j) (hm : L.port v j ∉ inside H S) :
    L.port v p ∈ inside H S := by
  have hh := support_omission L v ({S} : Finset (Finset V)) (by simp [hs]) S (by simp [hv])
  simp only [decide_eq_true_eq] at hh
  fin_cases p <;> fin_cases j <;> first | contradiction | tauto

theorem internal_exit_lift (S : Finset V) (hs : eligible H S) (v : V) (p j k : Fin 3)
    (hpj : p ≠ j) (hpk : p ≠ k) (hjk : j ≠ k) :
    ((v,p) ∈ liftSet L S ∧ Sum.inl (v,k) ∉ inside (Tr L) (liftSet L S)) ↔
      (v ∈ S ∧ L.port v j ∉ inside H S) := by
  have he := internal_pair_ends L v p j k hpj hpk hjk
  rw [mem_inside_iff_endpoints,he,Finset.insert_subset_iff,Finset.singleton_subset_iff,
    mem_liftSet_iff,mem_liftSet_iff]
  constructor
  · rintro ⟨⟨hv,hp⟩,hn⟩
    exact ⟨hv,fun hj => hn ⟨⟨hv,hp⟩,⟨hv,hj⟩⟩⟩
  · rintro ⟨hv,hj⟩
    exact ⟨⟨hv,distinct_ports_if_omitted L S hs v hv p j hpj hj⟩,fun h => hj h.2.2⟩

theorem internal_not_exit_block (v w : V) (p j k : Fin 3)
    (hpj : p ≠ j) (hpk : p ≠ k) (hjk : j ≠ k) :
    ¬ ((v,p) ∈ triBlock w ∧ Sum.inl (v,k) ∉ inside (Tr L) (triBlock w)) := by
  intro h
  have hv := (mem_triBlock w (v,p)).mp h.1
  apply h.2
  rw [mem_inside_iff_endpoints,internal_pair_ends L v p j k hpj hpk hjk,
    Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨h.1,(mem_triBlock w (v,j)).mpr hv⟩

theorem internal_port_index (v : V) (p k : Fin 3) (hk : p ≠ k) :
    ∃ i : Fin 3, (trLabel L).port (v,p) i = Sum.inl (v,k) := by
  apply port_onto
  exact (mem_ports (Tr L) _ _).mpr ((in_trEnds_internal L v v p k).mpr ⟨rfl,hk⟩)

theorem complementary_ports (j : Fin 3) : ∃ p k : Fin 3, p ≠ j ∧ p ≠ k ∧ j ≠ k := by
  fin_cases j
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

#print axioms mem_liftSet_iff
#print axioms ext_inside_lift_iff
#print axioms ext_not_inside_block
#print axioms internal_pair_ends
#print axioms distinct_ports_if_omitted
#print axioms internal_exit_lift
#print axioms internal_not_exit_block
#print axioms internal_port_index
#print axioms complementary_ports

theorem project_unit_face (w : Finset (TrVertex V) → ℝ) (y : V → ℝ) (x : Finset V → ℝ)
    (hs : ∀ S, x S ≠ 0 → eligible H S)
    (transport : ∀ f : Finset (TrVertex V) → ℝ,
      (∑ A,w A * f A) = (∑ v,y v * f (triBlock v)) + ∑ S,x S * f (liftSet L S))
    (d : ℝ)
    (hq : ∀ u, (∑ A : Finset (TrVertex V), if u ∈ A then w A else 0) = 1)
    (hb : ∀ u i, (∑ A : Finset (TrVertex V),
      if u ∈ A ∧ (trLabel L).port u i ∉ inside (Tr L) A then w A else 0) = d) :
    (∀ v,y v=d) ∧ (∀ v, M06.V77.cover Finset.univ x v = 1) ∧
       (∀ v e, e∈ports H v → M06.V77.outgoing H Finset.univ x v e = d) := by
  classical
  have hext (v : V) (j : Fin 3) : y v = d := by
    let A0 (A : Finset (TrVertex V)) : ℝ :=
      if (v,j)∈A ∧ Sum.inr (L.port v j) ∉ inside (Tr L) A then 1 else 0
    have Htransport := transport A0
    have eport : (trLabel L).port (v,j) 0 = Sum.inr (L.port v j) := by simp [trLabel,trPortFun]
    have HH := hb (v,j) 0
    rw [eport] at HH
    have hY (w : V) : A0 (triBlock w) = if v=w then 1 else 0 := by
      simp [A0,mem_triBlock,ext_not_inside_block L w w]
    have hX (S : Finset V) : A0 (liftSet L S) = 0 := by
      simp [A0,mem_liftSet_iff L S v j,ext_inside_lift_iff]
    simp_rw [hY,hX,mul_zero,Finset.sum_const_zero,add_zero,mul_ite,mul_one,mul_zero] at Htransport
    rw [show (∑ w, if v=w then y w else 0) = y v by simp [eq_comm]] at Htransport
    have H' : (∑ A,w A * A0 A) = d := by simpa [A0,mul_ite] using HH
    exact Htransport.symm.trans H'
  have hexit (v : V) (j : Fin 3) :
        (∑ S : Finset V, if v∈S ∧ L.port v j ∉ inside H S then x S else 0) = d := by
    obtain ⟨p,k,hpj,hpk,hjk⟩ := complementary_ports j
    obtain ⟨i,hi⟩ := internal_port_index L v p k hpk
    let A0 (A : Finset (TrVertex V)) : ℝ :=
      if (v,p)∈A ∧ Sum.inl (v,k) ∉ inside (Tr L) A then 1 else 0
    have Htransport := transport A0
    have hY (w : V) : A0 (triBlock w) = 0 := by
      simp [A0,internal_not_exit_block L v w p j k hpj hpk hjk]
    have hX (S : Finset V) : x S * A0 (liftSet L S) =
        if v∈S ∧ L.port v j ∉ inside H S then x S else 0 := by
      by_cases h : x S = 0
      · simp [h]
      · simp [A0,mul_ite,internal_exit_lift L S (hs S h) v p j k hpj hpk hjk]
    simp_rw [hY,hX,mul_zero,Finset.sum_const_zero,zero_add] at Htransport
    have HH := hb (v,p) i
    rw [hi] at HH
    have H' : (∑ A,w A * A0 A) = d := by simpa [A0,mul_ite] using HH
    exact Htransport.symm.trans H'
  refine ⟨fun v => hext v 0,?_,?_⟩
  · intro v
    let A0 (A : Finset (TrVertex V)) : ℝ := if (v,0)∈A then 1 else 0
    have Htransport := transport A0
    have hY (w : V) : A0 (triBlock w) = if v=w then 1 else 0 := by simp [A0,mem_triBlock]
    have hX (S : Finset V) : x S * A0 (liftSet L S) = if v∈S ∧ L.port v 0 ∈ inside H S then x S else 0 := by
      simp [A0,mul_ite,mem_liftSet_iff]
    simp_rw [hY,hX,mul_ite,mul_one,mul_zero] at Htransport
    rw [show (∑ w, if v=w then y w else 0) = y v by simp [eq_comm],hext v 0] at Htransport
    have HH := hq (v,0)
    have H' : (∑ A,w A * A0 A) = 1 := by simpa [A0,mul_ite] using HH
    have hsplit : M06.V77.cover Finset.univ x v =
        (∑ S : Finset V, if v∈S ∧ L.port v 0 ∈ inside H S then x S else 0) +
        (∑ S : Finset V, if v∈S ∧ L.port v 0 ∉ inside H S then x S else 0) := by
      unfold M06.V77.cover
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : v∈S <;> by_cases he : L.port v 0 ∈ inside H S <;> simp [h,he]
    rw [hsplit,hexit v 0]
    linarith
  · intro v e he
    obtain ⟨j,hj⟩ := port_onto L v e he
    rw [← hj]
    exact hexit v j

#print axioms project_unit_face
end TIR2.V81.Triangle
