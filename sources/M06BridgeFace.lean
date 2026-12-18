import M06BridgeExtract

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72

namespace M06.Bridge
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

theorem synth_star_single (e : E) (v : V) :
    selected (synthesis L {e} v) 3 = decide (e ∈ ports G v) := by
  let a := (L.port v) 0
  let b := (L.port v) 1
  let c := (L.port v) 2
  have ab : a ≠ b := fun he => (by decide : (0 : Fin 3) ≠ 1) ((L.port v).injective he)
  have ac : a ≠ c := fun he => (by decide : (0 : Fin 3) ≠ 2) ((L.port v).injective he)
  have bc : b ≠ c := fun he => (by decide : (1 : Fin 3) ≠ 2) ((L.port v).injective he)
  have H : e ∈ ports G v ↔ a=e ∨ b=e ∨ c=e := by
    constructor
    · intro he
      obtain ⟨i,hi⟩ := port_onto L v e he
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    · rintro (ha|hb|hc)
      · exact ha ▸ port_mem L v 0
      · exact hb ▸ port_mem L v 1
      · exact hc ▸ port_mem L v 2
  unfold synthesis
  simp only [Finset.mem_singleton,H]
  change selected (buildMask (decide (a=e)) (decide (b=e)) (decide (c=e))) 3 = _
  by_cases ha : a=e <;> by_cases hb : b=e <;> by_cases hc : c=e
  all_goals try (exfalso; first | exact ab (ha.trans hb.symm) | exact ac (ha.trans hc.symm) | exact bc (hb.trans hc.symm))
  all_goals simp only [ha,hb,hc,decide_true,decide_false,false_or,true_or,or_false]; rfl

theorem flag_inside_iff_not_cut (S : Finset V) (v : V) (hv : v ∈ S) (i : Fin 3) :
    (L.port v i ∈ inside G S) ↔ L.port v i ∉ cut G S := by
  have hpos : 0 < (S ∩ G.ends (L.port v i)).card :=
    Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨hv,(mem_ports G v _).mp (port_mem L v i)⟩⟩
  have hmax := Finset.card_le_card (Finset.inter_subset_right :
    S ∩ G.ends (L.port v i) ⊆ G.ends (L.port v i))
  rw [G.loopless] at hmax
  simp only [inside,cut,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem support_omission (v : V) (U : Finset (Finset V))
    (hU : ∀ S ∈ U, eligible G S) :
    atMostOneOmission (fun S => decide (S ∈ U ∧ v ∈ S))
      (fun S i => decide (L.port v i ∈ inside G S)) := by
  intro S hs
  obtain ⟨hS,hv⟩ := of_decide_eq_true hs
  have hd := (hU S hS).2.2 v hv
  rw [← synthesis_degree L,row_count,Fin.sum_univ_three] at hd
  simp only [synth_flag] at hd
  dsimp only
  generalize ha : decide (L.port v 0 ∈ inside G S) = a at hd ⊢
  generalize hb : decide (L.port v 1 ∈ inside G S) = b at hd ⊢
  generalize hc : decide (L.port v 2 ∈ inside G S) = c at hd ⊢
  cases a <;> cases b <;> cases c <;> (first | decide | exact False.elim (by contradiction))

theorem cutConnected_eqvGen (h : cutConnected G (Finset.univ : Finset V) (inside G Finset.univ)) :
    ∀ v w, Relation.EqvGen (Incident G) v w := by
  classical
  intro v w
  let U := (Finset.univ : Finset V).filter fun a => Relation.EqvGen (Incident G) v a
  by_contra hn
  have hU : U ≠ Finset.univ := by
    intro he
    have hw : w ∈ U := by simp [he]
    exact hn (Finset.mem_filter.mp (show w ∈ (Finset.univ : Finset V).filter _ from hw)).2
  have hv : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.EqvGen.refl v⟩
  obtain ⟨e,he,hcross⟩ := h U (Finset.subset_univ _) ⟨v,hv⟩ hU
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcross
  obtain ⟨b,c,hne,heq⟩ := Finset.card_eq_two.mp (G.loopless e)
  have ha' : a ∈ U ∩ G.ends e := by rw [ha]; simp
  have hab : a=b ∨ a=c := by simpa [heq] using (Finset.mem_inter.mp ha').2
  have hva : Relation.EqvGen (Incident G) v a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha').1).2
  have hall (x : V) (hx : x ∈ G.ends e) : x ∈ U ∩ G.ends e := by
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hx⟩
    exact Relation.EqvGen.trans _ _ _ hva (Relation.EqvGen.rel _ _ ⟨e,(Finset.mem_inter.mp ha').2,hx⟩)
  have hb : b ∈ U ∩ G.ends e := hall b (by simp [heq])
  have hc : c ∈ U ∩ G.ends e := hall c (by simp [heq])
  rw [ha,Finset.mem_singleton] at hb hc
  exact hne (hb.trans hc.symm)

end M06.Bridge

namespace M06.Bridge
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

set_option maxHeartbeats 1500000 in
theorem extract_face (z : Kind V E → ℝ) (r : V → ℝ)
    (hu : eligible G Finset.univ)
    (hf : LPFeasible (encodeMask L) z)
    (hs : ∀ S, 0 < z (.inr (.inr S)) → eligible G S ∧ cost G r S = 6)
    (hm : ∀ v i, RealLP.oddMult (r v) * (flagMass (encodeMask L) z v i - 1) = 0) :
    ∃ D : OptimalData G r, (∀ v, (D.localFace v).l = z (.inl v)) ∧
      (∀ v i, (D.localFace v).d i = z (.inr (.inl (L.port v i)))) ∧
      (∀ S, D.x S = z (.inr (.inr S))) ∧
      (∀ S, 0 < z (.inr (.inr S)) → S ∈ D.fam) ∧
      (∀ u i v j, D.sels u i = D.sels v j → (D.localFace u).T i = (D.localFace v).T j) ∧
      (∀ v i, (D.localFace v).T i = flagMass (encodeMask L) z v i) := by
  classical
  let U : Finset (Finset V) := insert Finset.univ (Finset.univ.filter fun S => 0 < z (.inr (.inr S)))
  let x : Finset V → ℝ := fun S => z (.inr (.inr S))
  let here (v : V) (S : Finset V) : Bool := decide (S ∈ U ∧ v ∈ S)
  let next (v : V) (S : Finset V) (i : Fin 3) : Bool := decide (L.port v i ∈ inside G S)
  let l (v : V) := z (.inl v)
  let d (v : V) (i : Fin 3) := z (.inr (.inl (L.port v i)))
  have hU (S : Finset V) (hS : S ∈ U) : eligible G S := by
    rcases Finset.mem_insert.mp hS with rfl|h
    · exact hu
    · exact (hs S (Finset.mem_filter.mp h).2).1
  have off (S : Finset V) (hS : S ∉ U) : x S = 0 := by
    apply le_antisymm _ (hf.1 _)
    apply le_of_not_gt
    intro hp
    exact hS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
  have split_read (f : (V → Mask) → ℝ) :
      ∑ j : Kind V E, z j * f (encodeMask L j) =
        (∑ v, l v * f (singleTrio v)) +
          (∑ e, z (.inr (.inl e)) * f (synthesis L {e})) +
          ∑ S, x S * f (synthesis L (inside G S)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
    rfl
  have read_support (f : (V → Mask) → Bool) (v : V)
      (g : Finset V → Bool)
      (on : ∀ S ∈ U, v ∈ S → f (synthesis L (inside G S)) = g S)
      (offv : ∀ S, v ∉ S → f (synthesis L (inside G S)) = false) :
      (∑ S, x S * (if f (synthesis L (inside G S)) then 1 else 0)) =
        ∑ S, if here v S && g S then x S else 0 := by
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : S ∈ U
    · by_cases hv : v ∈ S
      · simp [here,hS,hv,on S hS hv]
      · simp [here,hv,offv S hv]
    · simp [here,hS,off S hS]
  have corner (v : V) (i : Fin 3) : l v + d v i + supportBoundary x (here v) (next v) i = 1 := by
    let j := Fin.castLE (by decide : 3 ≤ 4) i
    have H := hf.2.1 (v,j)
    change (∑ c, z c * (if (v,j) ∈ pointColumn (encodeMask L) c then 1 else 0)) = 1 at H
    simp only [pointColumn,Finset.mem_filter,Finset.mem_univ,true_and] at H
    rw [split_read (fun m => if selected (m v) j then 1 else 0)] at H
    have htr (w : V) : selected (singleTrio w v) j = decide (v=w) := by
      by_cases hw : v=w
      · subst w
        fin_cases i <;> simp [j,singleTrio,cornerTrio,selected]
      · fin_cases i <;> simp [j,singleTrio,hw,zeroMask,selected]
    simp only [htr,j,synth_corner_single] at H
    simp only [decide_eq_true_eq,mul_ite,mul_one,mul_zero] at H
    have sum_l : (∑ w, if v = w then l w else 0) = l v := by
      simp [eq_comm]
    have sum_d : (∑ e, if (L.port v) i = e then z (.inr (.inl e)) else 0) = d v i := by
      simp [eq_comm,d]
    rw [sum_l,sum_d] at H
    have hs' := read_support (fun m => selected (m v) j) v (fun S => !next v S i)
      (fun S hS hv => synth_corner_of_min_degree L _ _ _ ((hU S hS).2.2 v hv))
      (fun S hv => by dsimp only; rw [synthesis_off L _ S (by rfl) v hv]; fin_cases i <;> rfl)
    simp only [mul_ite,mul_one,mul_zero] at hs'
    rw [hs'] at H
    exact H
  have star (v : V) : (∑ i, d v i) + supportStar x (here v) (next v) = 1 := by
    have H := hf.2.1 (v,3)
    simp only [pointColumn,Finset.mem_filter,Finset.mem_univ,true_and] at H
    rw [split_read (fun m => if selected (m v) 3 then 1 else 0)] at H
    have htr (w : V) : selected (singleTrio w v) 3 = false := by
      by_cases hw : v=w <;> simp [singleTrio,hw,cornerTrio,zeroMask,selected]
    simp only [htr,Bool.false_eq_true,ite_false,mul_zero,Finset.sum_const_zero,zero_add,
      synth_star_single L,decide_eq_true_eq,mul_ite,mul_one] at H
    have hd' : (∑ e, if e ∈ ports G v then z (.inr (.inl e)) else 0) = ∑ i,d v i := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← L.onboard,Finset.sum_map]
    have hs' := read_support (fun m => selected (m v) 3) v
      (fun S => next v S 0 && next v S 1 && next v S 2)
      (fun S hS hv => synth_star_of_min_degree L _ _ ((hU S hS).2.2 v hv))
      (fun S hv => by dsimp only; rw [synthesis_off L _ S (by rfl) v hv]; rfl)
    simp only [mul_ite,mul_one,mul_zero] at hs'
    rw [hd',hs'] at H
    simpa [supportStar,Bool.and_assoc] using H
  have flag (v : V) (i : Fin 3) :
      flagMass (encodeMask L) z v i = supportFlag x (here v) (next v) i + d v i := by
    unfold flagMass
    rw [split_read (fun m => (flagAt (m v) i).toNat)]
    have htr (w : V) : flagAt (singleTrio w v) i = false := by
      by_cases hw : v=w <;> fin_cases i <;> simp [singleTrio,hw,cornerTrio,zeroMask,flagAt,flags]
    have hb (b : Bool) : (b.toNat:ℝ) = if b then 1 else 0 := by cases b <;> norm_num
    simp only [hb,htr,Bool.false_eq_true,ite_false,mul_zero,Finset.sum_const_zero,zero_add,
      synth_flag L _ v i,decide_eq_true_eq,Finset.mem_singleton,mul_ite,mul_one] 
    have hd' : (∑ e, if (L.port v) i = e then z (.inr (.inl e)) else 0) = d v i := by simp [eq_comm,d]
    have hs' := read_support (fun m => flagAt (m v) i) v (fun S => next v S i)
      (fun S _ _ => synth_flag L _ _ _) (fun S hv => by dsimp only; rw [synthesis_off L _ S (by rfl) v hv]; fin_cases i <;> rfl)
    simp only [mul_ite,mul_one,mul_zero,synth_flag,decide_eq_true_eq] at hs'
    rw [hd',hs']
    exact add_comm _ _
  have Tconsistent (u : V) (i : Fin 3) (v : V) (j : Fin 3)
      (heq : L.port u i = L.port v j) :
      flagMass (encodeMask L) z u i = flagMass (encodeMask L) z v j := by
      have he := (mem_ports G u _).mp (port_mem L u i)
      have he' := (mem_ports G v _).mp (port_mem L v j)
      unfold flagMass
      apply Finset.sum_congr rfl
      intro c _
      have hcc (h : coherent L (encodeMask L c)) :
          flagAt (encodeMask L c u) i = flagAt (encodeMask L c v) j := by
        have ht (w : V) (k : Fin 3) : L.port w k ∈ localActive L (encodeMask L c) w ↔
            flagAt (encodeMask L c w) k = true := by simp [localActive,(L.port w).injective.eq_iff]
        have hC : flagAt (encodeMask L c u) i = true ↔ flagAt (encodeMask L c v) j = true := by
          rw [← ht,← ht,heq]
          exact h (L.port v j) u (heq ▸ he) v he'
        cases hu' : flagAt (encodeMask L c u) i <;>
          cases hv' : flagAt (encodeMask L c v) j <;> simp_all
      have hh : coherent L (encodeMask L c) := by
        rcases c with w|e'|S
        · exact (singleTrio_minimal L w).1
        · exact synthesis_coherent L _
        · exact synthesis_coherent L _
      rw [hcc hh]
  let localFace (v : V) := localFromTightColumns x (here v) (next v) (l v) (d v)
    (fun S => hf.1 _) (fun i => hf.1 _) (support_omission L v U hU) (corner v) (star v)
    (fun i => flag v i ▸ flagMass_ge_one _ _ hf v i)
  let D : OptimalData G r := {
    localFace := localFace
    sels := fun v => L.port v
    faithful := fun v => (L.port v).injective
    memPort := port_mem L
    ontoPort := port_onto L
    adj := Incident G
    connected := cutConnected_eqvGen hu.2.1
    shared := by
      rintro u v ⟨e,he,he'⟩
      obtain ⟨i,hi⟩ := port_onto L u e ((mem_ports G u e).mpr he)
      obtain ⟨j,hj⟩ := port_onto L v e ((mem_ports G v e).mpr he')
      refine ⟨i,j,by change d u i = d v j; simp [d,hi,hj],?_⟩
      change supportFlag x (here u) (next u) i + d u i = supportFlag x (here v) (next v) j + d v j
      rw [← flag,← flag]
      exact Tconsistent u i v j (hi.trans hj.symm)
    fam := U
    coverAll := Finset.mem_insert_self _ _
    x := x
    positiveSupport := fun S _ => hf.1 _
    sat := by
      intro S hS hne
      exact hs _ (Finset.mem_filter.mp ((Finset.mem_insert.mp hS).resolve_left hne)).2
    cross := by
      intro v i
      change supportBoundary x (here v) (next v) i = _
      unfold supportBoundary
      rw [← Finset.sum_filter]
      have hset : Finset.univ.filter (fun S => (here v S && !next v S i) = true) =
          U.filter (fun S => v∈S ∧ L.port v i ∈ cut G S) := by
        ext S
        by_cases hv : v∈S
        · have H := flag_inside_iff_not_cut L S v hv i
          simp [here,next,hv,H]
        · simp [here,hv]
      rw [hset]
    coverEq := by
      intro v
      change supportCover x (here v) = _
      unfold supportCover
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp [here]
    comp := by
      intro v i
      change RealLP.oddMult (r v) * (supportFlag x (here v) (next v) i + d v i - 1) = 0
      rw [← flag]
      exact hm v i }
  refine ⟨D,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun S h => Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),?_,?_⟩
  · intro u i v j h
    change supportFlag x (here u) (next u) i + d u i = supportFlag x (here v) (next v) j + d v j
    rw [← flag,← flag]
    exact Tconsistent u i v j h
  · exact fun v i => (flag v i).symm

end M06.Bridge
