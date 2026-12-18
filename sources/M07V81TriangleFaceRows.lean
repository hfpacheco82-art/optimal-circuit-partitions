import M06BridgeFace
import M07V81TriangleBudget

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72 M06.Bridge
namespace TIR2.V81.Triangle
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {G : Network X Y} (L : Labelling G)

set_option maxHeartbeats 1500000 in
/-- Extract the literal corner/edge/support reads without requiring any
symmetric budget on the expanded graph. Only degrees and unit port flags
are used. -/
theorem unit_face_reads (z : Kind X Y → ℝ)
    (hu : eligible G Finset.univ)
    (hNN : ∀ c,0 ≤ z c)
    (hDeg : ∀ p : X × Fin 4,
      (∑ c, z c * (if p∈pointColumn (encodeMask L) c then 1 else 0)) = 1)
    (hs : ∀ S, 0 < z (.inr (.inr S)) → ∀ v∈S, 2 ≤ subdegree G (inside G S) v)
    (hunit : ∀ v i, flagMass (encodeMask L) z v i = 1) :
    ∃ delta : ℝ, 0 ≤ delta ∧
       (∀ v, z (.inl v) = 1-2*delta) ∧
       (∀ e, z (.inr (.inl e)) = delta) ∧
       (∀ v, (∑ S : Finset X, if v∈S then z (.inr (.inr S)) else 0) = 1) ∧
       (∀ v i, (∑ S : Finset X,
          if v∈S ∧ L.port v i ∉ inside G S then z (.inr (.inr S)) else 0) = delta) := by
  classical
  let U : Finset (Finset X) := insert Finset.univ (Finset.univ.filter fun S => 0 < z (.inr (.inr S)))
  let x : Finset X → ℝ := fun S => z (.inr (.inr S))
  let here (v : X) (S : Finset X) : Bool := decide (S ∈ U ∧ v ∈ S)
  let next (v : X) (S : Finset X) (i : Fin 3) : Bool := decide (L.port v i ∈ inside G S)
  let l (v : X) := z (.inl v)
  let d (v : X) (i : Fin 3) := z (.inr (.inl (L.port v i)))
  have hU (S : Finset X) (hS : S ∈ U) : ∀ v∈S, 2 ≤ subdegree G (inside G S) v := by
    rcases Finset.mem_insert.mp hS with rfl|h
    · exact hu.2.2
    · exact hs S (Finset.mem_filter.mp h).2
  have off (S : Finset X) (hS : S ∉ U) : x S = 0 := by
    apply le_antisymm _ (hNN _)
    apply le_of_not_gt
    intro hp
    exact hS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
  have split_read (f : (X → Mask) → ℝ) :
      ∑ j : Kind X Y, z j * f (encodeMask L j) =
        (∑ v, l v * f (singleTrio v)) +
          (∑ e, z (.inr (.inl e)) * f (synthesis L {e})) +
          ∑ S, x S * f (synthesis L (inside G S)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
    rfl
  have read_support (f : (X → Mask) → Bool) (v : X)
      (g : Finset X → Bool)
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
  have corner (v : X) (i : Fin 3) : l v + d v i + supportBoundary x (here v) (next v) i = 1 := by
    let j := Fin.castLE (by decide : 3 ≤ 4) i
    have H := hDeg (v,j)
    change (∑ c, z c * (if (v,j) ∈ pointColumn (encodeMask L) c then 1 else 0)) = 1 at H
    simp only [pointColumn,Finset.mem_filter,Finset.mem_univ,true_and] at H
    rw [split_read (fun m => if selected (m v) j then 1 else 0)] at H
    have htr (w : X) : selected (singleTrio w v) j = decide (v=w) := by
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
      (fun S hS hv => synth_corner_of_min_degree L _ _ _ (hU S hS v hv))
      (fun S hv => by dsimp only; rw [synthesis_off L _ S (by rfl) v hv]; fin_cases i <;> rfl)
    simp only [mul_ite,mul_one,mul_zero] at hs'
    rw [hs'] at H
    exact H
  have star (v : X) : (∑ i, d v i) + supportStar x (here v) (next v) = 1 := by
    have H := hDeg (v,3)
    simp only [pointColumn,Finset.mem_filter,Finset.mem_univ,true_and] at H
    rw [split_read (fun m => if selected (m v) 3 then 1 else 0)] at H
    have htr (w : X) : selected (singleTrio w v) 3 = false := by
      by_cases hw : v=w <;> simp [singleTrio,hw,cornerTrio,zeroMask,selected]
    simp only [htr,Bool.false_eq_true,ite_false,mul_zero,Finset.sum_const_zero,zero_add,
      synth_star_single L,decide_eq_true_eq,mul_ite,mul_one] at H
    have hd' : (∑ e, if e ∈ ports G v then z (.inr (.inl e)) else 0) = ∑ i,d v i := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← L.onboard,Finset.sum_map]
    have hs' := read_support (fun m => selected (m v) 3) v
      (fun S => next v S 0 && next v S 1 && next v S 2)
      (fun S hS hv => synth_star_of_min_degree L _ _ (hU S hS v hv))
      (fun S hv => by dsimp only; rw [synthesis_off L _ S (by rfl) v hv]; rfl)
    simp only [mul_ite,mul_one,mul_zero] at hs'
    rw [hd',hs'] at H
    simpa [supportStar,Bool.and_assoc] using H
  have flag (v : X) (i : Fin 3) :
      flagMass (encodeMask L) z v i = supportFlag x (here v) (next v) i + d v i := by
    unfold flagMass
    rw [split_read (fun m => (flagAt (m v) i).toNat)]
    have htr (w : X) : flagAt (singleTrio w v) i = false := by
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
  have noOm (v : X) : atMostOneOmission (here v) (next v) := by
    intro S hs
    obtain ⟨hS,hv⟩ := of_decide_eq_true hs
    have hd := hU S hS v hv
    rw [← synthesis_degree L,row_count,Fin.sum_univ_three] at hd
    simp only [synth_flag] at hd
    dsimp only [next]
    generalize ha : decide (L.port v 0 ∈ inside G S) = a at hd ⊢
    generalize hb : decide (L.port v 1 ∈ inside G S) = b at hd ⊢
    generalize hc : decide (L.port v 2 ∈ inside G S) = c at hd ⊢
    cases a <;> cases b <;> cases c <;> (first | decide | exact False.elim (by contradiction))
  let face (v : X) := localFromTightColumns x (here v) (next v) (l v) (d v)
    (fun S => hNN _) (fun i => hNN _) (noOm v) (corner v) (star v)
    (fun i => flag v i ▸ (hunit v i).ge)
  have fT (v : X) (i : Fin 3) : (face v).T i = 1 := (flag v i).symm.trans (hunit v i)
  have hex (v : X) (i : Fin 3) : excess (face v) i = 0 := by simp [excess,fT]
  obtain ⟨s,_⟩ := hu.1
  let δ := delta (face s)
  have fδ : ∀ v, delta (face v) = δ := by
    intro v
    exact const_delta face (Incident G)
      (by
        rintro a b ⟨e,he,hf⟩
        obtain ⟨i,hi⟩ := port_onto L a e ((mem_ports G a e).mpr he)
        obtain ⟨j,hj⟩ := port_onto L b e ((mem_ports G b e).mpr hf)
        refine ⟨i,j,?_,by rw [fT,fT]⟩
        change d a i = d b j
        simp [d,hi,hj])
      (cutConnected_eqvGen hu.2.1) v s
  have fD (v : X) (i : Fin 3) : d v i = δ := by
    change (face v).d i = δ
    simp [d_eq_delta_excess,fδ,hex]
  have no (v : X) (i : Fin 3) : 0 ≤ d v i := hNN _
  refine ⟨δ,fD s 0 ▸ no s 0,?_,?_,?_,?_⟩
  · intro v
    change (face v).l = _
    simp [l_eq,fδ,hex]
  · intro e
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [G.loopless]; decide : 0 < (G.ends e).card)
    obtain ⟨i,hi⟩ := port_onto L v e ((mem_ports G v e).mpr hv)
    simpa [d,hi] using fD v i
  · intro v
    have H : (face v).q = 1 := by simp [q_eq,hex]
    change supportCover x (here v) = 1 at H
    rw [← H]
    unfold supportCover
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : S ∈ U <;> by_cases hv : v ∈ S <;> simp [here,hS,hv,off] <;> first | rfl | exact off S hS
  · intro v i
    have H : (face v).b i = δ := by simp [b_eq,fδ,hex]
    change supportBoundary x (here v) (next v) i = δ at H
    rw [← H]
    unfold supportBoundary
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : S ∈ U <;> by_cases hv : v ∈ S <;>
      by_cases hp : L.port v i ∈ inside G S <;>
      simp [here,next,hS,hv,hp,off] <;> first | rfl | exact off S hS

#print axioms unit_face_reads
end TIR2.V81.Triangle
