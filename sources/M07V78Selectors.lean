import M06BridgePhysical

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72 M06.Bridge
namespace M07.V78.Selectors
variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {G : Network V E} (L : Labelling G)

/-- Actual point degrees and the original local selector rows only. -/
def Feasible (m : C → V → Mask) (z : C → ℝ) : Prop :=
  (∀ c, 0 ≤ z c) ∧
  (∀ p : V × Fin 4, (∑ c, z c * (if p∈pointColumn m c then 1 else 0))=1) ∧
  ∀ v i, 1 ≤ M06.Bridge.flagMass m z v i

theorem of_full {m : C → V → Mask} {z : C → ℝ} (hf : LPFeasible m z) : Feasible m z :=
  ⟨hf.1,hf.2.1,fun v i => M06.Bridge.flagMass_ge_one m z hf v i⟩

theorem aggregates {m : C → V → Mask} {z : C → ℝ} (h : Feasible m z) :
    (∀ v, (∑ c, z c * (k (m c v):ℝ))=3) ∧
    (∀ v, (∑ c, z c * (s (m c v):ℝ))=1) := by
  constructor
  · intro v
    have H₀ := h.2.1 (v,0)
    have H₁ := h.2.1 (v,1)
    have H₂ := h.2.1 (v,2)
    simp only [pointColumn,Finset.mem_filter,Finset.mem_univ,true_and] at H₀ H₁ H₂
    have h0 (x : Mask) : (if selected x 0 then (1:ℝ) else 0) = (x.1.toNat:ℝ) := by
      cases h' : x.1 <;> simp [selected,h']
    have h1 (x : Mask) : (if selected x 1 then (1:ℝ) else 0) = (x.2.1.toNat:ℝ) := by
      cases h' : x.2.1 <;> simp [selected,h']
    have h2 (x : Mask) : (if selected x 2 then (1:ℝ) else 0) = (x.2.2.1.toNat:ℝ) := by
      cases h' : x.2.2.1 <;> simp [selected,h']
    simp only [h0] at H₀
    simp only [h1] at H₁
    simp only [h2] at H₂
    unfold k
    push_cast
    simp_rw [mul_add,Finset.sum_add_distrib,H₀,H₁,H₂]
    norm_num
  · intro v
    have H := h.2.1 (v,3)
    have h3 (x : Mask) : (if selected x 3 then (1:ℝ) else 0) = (s x:ℝ) := by
      cases h' : x.2.2.2 <;> simp [selected,s,h']
    simpa only [pointColumn,Finset.mem_filter,Finset.mem_univ,true_and,h3] using H


theorem literal_complementarity (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hf : Feasible m z)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q)
    (hunit : (∑ v,q v) = 1) (hopt : (∑ c,z c) = (Fintype.card V:ℝ) + 1) :
    (∀ v i, RealLP.oddMult (q v:ℝ) * (flagMass m z v i - 1) = 0) ∧
    (∀ c, 0 < z c → TIR2.Amigo05.V70.columnPrice m q c = 1) := by
  classical
  let r : V → ℝ := fun v => (q v:ℝ)
  have hr v : r v ≤ 1/6 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (hq v).2
    push_cast at hh
    exact hh
  have hm v : 0 ≤ RealLP.oddMult (r v) := RealLP.odd_mult_nonnegative _ (hr v)
  have hsum : (∑ v, r v)=1 := by dsimp [r]; exact_mod_cast hunit
  have ht := RealLP.dual_identity m z r (aggregates hf).1 (aggregates hf).2
  rw [hsum,hopt,sub_self] at ht
  have hpar (v : V) : 3 ≤ RealLP.parityMass m z v := by rw [parityMass_eq_sum,Fin.sum_univ_three]; linarith [hf.2.2 v 0,hf.2.2 v 1,hf.2.2 v 2]
  have ha (v : V) (_ : v ∈ (Finset.univ : Finset V)) :
      0 ≤ RealLP.oddMult (r v) * (RealLP.parityMass m z v - 3) := mul_nonneg (hm v) (sub_nonneg.mpr (hpar v))
  have hc (c : C) : 1 ≤ RealLP.columnPrice m r c := by
    dsimp [r]
    rw [RealLP.rational_to_real]
    exact_mod_cast min_column_price L q (fun v => (hq v).1) hb (m c) (hmin c)
  have hz (c : C) (_ : c ∈ (Finset.univ : Finset C)) :
      0 ≤ z c * (RealLP.columnPrice m r c - 1) := mul_nonneg (hf.1 c) (sub_nonneg.mpr (hc c))
  have hA := Finset.sum_nonneg ha
  have hZ := Finset.sum_nonneg hz
  constructor
  · intro v i
    have H := Finset.single_le_sum ha (Finset.mem_univ v)
    have h₀ : RealLP.oddMult (r v) * (RealLP.parityMass m z v - 3) = 0 := by
      linarith [ha v (Finset.mem_univ v)]
    by_cases h' : RealLP.oddMult (r v) = 0
    · simp [← show r v = (q v:ℝ) from rfl,h']
    · have hP := (mul_eq_zero.mp h₀).resolve_left h'
      rw [parityMass_eq_sum,Fin.sum_univ_three] at hP
      have hF (j : Fin 3) := hf.2.2 v j
      have hfi : flagMass m z v i = 1 := by
        have h0 := hF 0 ; have h1 := hF 1 ; have h2 := hF 2
        fin_cases i
        · change flagMass m z v 0 = 1; linarith
        · change flagMass m z v 1 = 1; linarith
        · change flagMass m z v 2 = 1; linarith
      simp [hfi]
  · intro c hpos
    have H := Finset.single_le_sum hz (Finset.mem_univ c)
    have h₀ : z c * (RealLP.columnPrice m r c - 1) = 0 := by
      linarith [hz c (Finset.mem_univ c)]
    have h' := (mul_eq_zero.mp h₀).resolve_left hpos.ne'
    have h'' : RealLP.columnPrice m r c = 1 := by linarith
    dsimp [r] at h''
    rw [RealLP.rational_to_real] at h''
    exact_mod_cast h''

theorem encoding_exists (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hf : Feasible m z)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q)
    (hunit : (∑ v,q v) = 1) (hopt : (∑ c,z c) = (Fintype.card V:ℝ) + 1) :
    ∃ tags : C → Kind V E, ∀ c, 0 < z c → m c = encodeMask L (tags c) ∧
      ∀ S, tags c = .inr (.inr S) → eligible G S ∧ cost G (fun v => (q v:ℝ)) S = 6 := by
  classical
  have ht := (literal_complementarity L m z q hmin hf hq hb hunit hopt).2
  have H (c : C) : ∃ t : Kind V E, 0 < z c → m c = encodeMask L t ∧
      ∀ S, t = .inr (.inr S) → eligible G S ∧ cost G (fun v => (q v:ℝ)) S = 6 := by
    by_cases hz : 0 < z c
    · obtain ⟨v,hv⟩ | ⟨e,he⟩ | ⟨S,hS,hp,hEq⟩ :=
        tight_column_dichotomy L q (fun v => (hq v).1) hb (m c) (hmin c) (ht c hz)
      · exact ⟨.inl v,fun _ => ⟨hv,by simp⟩⟩
      · exact ⟨.inr (.inl e),fun _ => ⟨he,by simp⟩⟩
      · refine ⟨.inr (.inr S),fun _ => ⟨hEq,?_⟩⟩
        intro T hT
        obtain rfl : S = T := by simpa using hT
        refine ⟨hS,?_⟩
        have hcast : (((∑ v ∈ S,q v) + ((cut G S).card:ℚ)/6 : ℚ):ℝ) = ((1:ℚ):ℝ) :=
          congrArg (fun x : ℚ => (x:ℝ)) hp
        push_cast at hcast
        unfold cost
        linarith
    · exact ⟨.inr (.inr ∅),fun hh => (hz hh).elim⟩
  choose t ht using H
  exact ⟨t,ht⟩

theorem pushTags_feasible (tag : C → Kind V E) (m : C → V → Mask) (z : C → ℝ)
    (hf : Feasible m z) (hp : ∀ c, 0 < z c → m c = encodeMask L (tag c)) :
    Feasible (encodeMask L) (pushTags tag z) ∧ (∑ t,pushTags tag z t) = ∑ c,z c := by
  classical
  have read (g : (V → Mask) → ℝ) :
      ∑ t, pushTags tag z t * g (encodeMask L t) = ∑ c, z c * g (m c) := by
    rw [pushTags_reads]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hz : 0 < z c
    · rw [hp c hz]
    · have hzz : z c = 0 := le_antisymm (le_of_not_gt hz) (hf.1 c)
      simp [hzz]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t
    apply Finset.sum_nonneg
    intro c hc
    split <;> simp [hf.1 c]
  · intro p
    have H := read (fun u => if selected (u p.1) p.2 then 1 else 0)
    simpa [pointColumn] using H.trans (by simpa [pointColumn] using hf.2.1 p)
  · intro v i
    unfold flagMass
    rw [read (fun u => ((flagAt (u v) i).toNat : ℝ))]
    exact hf.2.2 v i
  · simpa using read (fun _ => 1)

set_option maxHeartbeats 1500000 in
theorem extract_face (z : Kind V E → ℝ) (r : V → ℝ)
    (hu : eligible G Finset.univ)
    (hf : Feasible (encodeMask L) z)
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
    (fun i => flag v i ▸ hf.2.2 v i)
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

theorem literal_optimum_support_of_geometry (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hf : Feasible m z)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q)
    (hu : eligible G Finset.univ)
    (hunit : (∑ v,q v) = 1) (hopt : (∑ c,z c) = (Fintype.card V:ℝ) + 1)
    (rigid : ∀ D : OptimalData G (fun v => (q v : ℝ)),
      (∀ u i v j, D.sels u i = D.sels v j → (D.localFace u).T i = (D.localFace v).T j) → Canonical G D) :
    ∀ c, 0 < z c → (∃ v, m c = singleTrio v) ∨ (m c = fun _ => starMask) := by
  classical
  obtain ⟨tags,ht⟩ := encoding_exists L m z q hmin hf hq hb hunit hopt
  let w : Kind V E → ℝ := pushTags tags z
  have hw := (pushTags_feasible L tags m z hf (fun c hc => (ht c hc).1)).1
  have hpos (c : C) (hc : 0 < z c) : 0 < w (tags c) := by
    refine hc.trans_le ?_
    have hh := Finset.single_le_sum (f := fun b => if tags b = tags c then z b else 0)
      (fun b (_ : b ∈ Finset.univ) => by dsimp only; split <;> simp [hf.1]) (Finset.mem_univ c)
    simpa [w,pushTags] using hh
  have hs (S : Finset V) (hs : 0 < w (.inr (.inr S))) :
      eligible G S ∧ cost G (fun v => (q v:ℝ)) S = 6 := by
    by_contra hn
    have H (c : C) (_ : c ∈ Finset.univ) :
        (if tags c = .inr (.inr S) then z c else 0) ≤ 0 := by
      split
      · rename_i h
        by_contra hc
        exact hn ((ht c (lt_of_not_ge hc)).2 S h)
      · exact le_rfl
    exact (not_le_of_gt hs) (Finset.sum_nonpos H)
  have hflags (v : V) (i : Fin 3) : flagMass (encodeMask L) w v i = flagMass m z v i := by
    unfold flagMass
    rw [show w = pushTags tags z from rfl,pushTags_reads]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : 0 < z c
    · rw [(ht c hc).1]
    · have hzz : z c = 0 := le_antisymm (le_of_not_gt hc) (hf.1 c)
      simp [hzz]
  have hc := (literal_complementarity L m z q hmin hf hq hb hunit hopt).1
  obtain ⟨D,hl,hd,hx,hsup,hconsistent,hflag⟩ := extract_face L w (fun v => (q v:ℝ)) hu hw hs
    (by intro v i; rw [hflags]; exact hc v i)
  have hcan := rigid D hconsistent
  intro c hc
  have hp := hpos c hc
  have he := (ht c hc).1
  rcases H : tags c with v | e | S
  · exact Or.inl ⟨v,by simpa [H,encodeMask] using he⟩
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [G.loopless e]; decide)
    obtain ⟨i,hi⟩ := port_onto L v e ((mem_ports G v e).mpr hv)
    have hzero := (hcan.1 v).2 i |>.1
    rw [hd,hi] at hzero
    rw [H,hzero] at hp
    exact (lt_irrefl _ hp).elim
  · have hS : S = Finset.univ := by
      by_contra hProper
      have hp' : 0 < w (.inr (.inr S)) := by simpa [H] using hp
      have hh := hcan.2.2 S (hsup S hp') hProper
      rw [hx] at hh
      linarith
    right
    rw [he,H,hS,encodeMask,synthesis_univ_stars]

theorem literal_unique_optimum_of_geometry [Nonempty V]
    (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hinj : Function.Injective m) (hf : Feasible m z)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q) (hu : eligible G Finset.univ)
    (hunit : (∑ v,q v) = 1) (hopt : (∑ c,z c) = (Fintype.card V:ℝ) + 1)
    (rigid : ∀ D : OptimalData G (fun v => (q v : ℝ)),
      (∀ u i v j, D.sels u i = D.sels v j → (D.localFace u).T i = (D.localFace v).T j) → Canonical G D)
    (part : Option V ↪ C) (hpart : ∀ a, m (part a) = partitionCols a) :
    (∀ c ∈ Set.range part, z c = 1) ∧ (∀ c ∉ Set.range part, z c = 0) := by
  classical
  have hh (c : C) (hc : 0<z c) : c ∈ Set.range part := by
    rcases literal_optimum_support_of_geometry L m z q hmin hf hq hb hu hunit hopt rigid c hc with ⟨v,hv⟩|hs
    · exact ⟨some v,hinj (by rw [hpart,hv]; rfl)⟩
    · exact ⟨none,hinj (by rw [hpart,hs]; rfl)⟩
  constructor
  · intro c hc
    obtain ⟨a,rfl⟩ := hc
    obtain ⟨p,hp⟩ := owner_every_part a
    have hd := hf.2.1 p
    have hmem : p ∈ pointColumn m (part a) := by simp [pointColumn,hpart,partition_owns,hp]
    rw [Finset.sum_eq_single (part a)] at hd
    · simpa [hmem] using hd
    · intro b _ hba
      by_cases hb : 0 < z b
      · obtain ⟨a',rfl⟩ := hh b hb
        have hN : p ∉ pointColumn m (part a') := by
          intro h
          have HE : owner p = a' := by simpa [pointColumn,hpart,partition_owns] using h
          exact hba (by rw [← HE,hp])
        simp [hN]
      · have hb' : z b = 0 := by linarith [hf.1 b]
        simp [hb']
    · simp
  · intro c hc
    by_cases hz : 0 < z c
    · exact (hc (hh c hz)).elim
    · linarith [hf.1 c]

theorem selector_value_upper (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hf : Feasible m z)
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1/6) (hb : geomBudget G q) (hunit : ∑ v, q v = 1) :
    ∑ c, z c ≤ (Fintype.card V : ℝ) + 1 := by
  have H := RealLP.dual_value_upper m z (fun v => (q v : ℝ)) hf.1
    (fun v => by have h := (Rat.cast_le (K := ℝ)).mpr (hq v).2; push_cast at h; exact h)
    (aggregates hf).1 (aggregates hf).2
    (fun v => by rw [parityMass_eq_sum,Fin.sum_univ_three]; linarith [hf.2.2 v 0,hf.2.2 v 1,hf.2.2 v 2])
    (fun c => by rw [RealLP.rational_to_real]; exact_mod_cast min_column_price L q (fun v => (hq v).1) hb (m c) (hmin c))
  have hs : ∑ v, (q v : ℝ) = 1 := by exact_mod_cast hunit
  rwa [hs] at H

/-- Literal value n+1 holds already for the local-selector relaxation. -/
theorem selector_original_value (q : V → ℚ) (hu : eligible G Finset.univ)
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1/6) (hb : geomBudget G q) (hunit : ∑ v, q v = 1) :
    ∃ z : FullCols L → ℝ, Feasible (originalMask L) z ∧
      (∑ c,z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : FullCols L → ℝ, Feasible (originalMask L) w → (∑ c,w c) ≤ ∑ c,z c := by
  obtain ⟨z,hz,hval⟩ := partition_lower_actual (originalMask L) (buildPartition L hu) (fun _ => rfl)
  exact ⟨z,of_full hz,hval,fun w hw => hval.symm ▸ selector_value_upper L _ w q (fun c => c.property) hw hq hb hunit⟩

end M07.V78.Selectors
#print axioms M07.V78.Selectors.of_full
#print axioms M07.V78.Selectors.aggregates
#print axioms M07.V78.Selectors.literal_complementarity
#print axioms M07.V78.Selectors.encoding_exists
#print axioms M07.V78.Selectors.pushTags_feasible
#print axioms M07.V78.Selectors.extract_face
#print axioms M07.V78.Selectors.literal_optimum_support_of_geometry
#print axioms M07.V78.Selectors.literal_unique_optimum_of_geometry
#print axioms M07.V78.Selectors.selector_value_upper
#print axioms M07.V78.Selectors.selector_original_value
