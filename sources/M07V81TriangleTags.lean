import M07V81TriangleEmpty
import M07V81TriangleBudget

namespace TIR2.V81.Triangle
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.Amigo04.Topology M05.Core
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : Network V E} (L : Labelling H)

theorem synthesis_edges {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : Network X Y} (K : Labelling G) (F : Finset Y) :
    activeEdges K (synthesis K F) = F := by
  ext f
  simp only [activeEdges,Finset.mem_biUnion,Finset.mem_univ,true_and,synthesis_active,
    Finset.mem_inter,mem_ports]
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · intro hf
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [G.loopless f]; decide)
    exact ⟨u,hf,hu⟩

theorem cheapest_synthesis (m : Patch V) (hm : coherent (trLabel L) m)
    (hcheap : ∀ u, m u = localWinner (flags (m u))) :
    m = synthesis (trLabel L) (activeEdges (trLabel L) m) := by
  funext u
  have hh (i : Fin 3) := active_trPort_bit L m hm u i
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  change decide ((trLabel L).port u 0 ∈ activeEdges (trLabel L) m) = _ at h0
  change decide ((trLabel L).port u 1 ∈ activeEdges (trLabel L) m) = _ at h1
  change decide ((trLabel L).port u 2 ∈ activeEdges (trLabel L) m) = _ at h2
  rw [synthesis,h0,h1,h2,hcheap u]
  generalize flags (m u) = s
  obtain ⟨a,b,c⟩ := s
  cases a <;> cases b <;> cases c <;> rfl

theorem liftSet_mem_iff (S : Finset V) (v : V) (j : Fin 3) :
    (v,j) ∈ liftSet L S ↔ L.port v j ∈ inside H S := by
  have hp := M06.Bridge.port_mem L v j
  simp only [liftSet,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨And.right,fun hh => ⟨?_,hh⟩⟩
  exact ((mem_inside_iff_endpoints H).1 hh) ((mem_ports H _ _).1 hp)

theorem inLift_external (S : Finset V) (e : E) :
    Sum.inr e ∈ inside (Tr L) (liftSet L S) ↔ e ∈ inside H S := by
  rw [mem_inside_iff_endpoints]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [H.loopless e]; decide)
    have h' := (liftSet_mem_iff L S v (extIndex L v e)).1
      (h (Finset.mem_map.mpr ⟨v,hv,rfl⟩))
    rwa [extIndex_spec _ _ _ hv] at h'
  · intro h u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
    apply (liftSet_mem_iff L S _ _).2
    rwa [extIndex_spec _ _ _ hv]

theorem inLift_internal (S : Finset V) (v : V) (p : Fin 3) :
    Sum.inl (v,p) ∈ inside (Tr L) (liftSet L S) ↔
      ∀ j, j ≠ p → L.port v j ∈ inside H S := by
  rw [mem_inside_iff_endpoints]
  constructor
  · exact fun h j hj =>
      (liftSet_mem_iff L S v j).1 (h ((in_trEnds_internal L v v j p).2 ⟨rfl,hj⟩))
  · rintro h ⟨w,j⟩ hj
    obtain ⟨hx,hj'⟩ := (in_trEnds_internal L w v j p).1 hj
    subst w
    exact (liftSet_mem_iff L S v j).2 (h j hj')

theorem intWinner_iff (m : Patch V)
    (h : ∀ v, intFlags L m v = interfaceWinner (extFlags L m v)) (v : V) (p : Fin 3) :
    Sum.inl (v,p) ∈ activeEdges (trLabel L) m ↔
      ∀ j, j ≠ p → L.port v j ∈ extSet L m := by
  have h01 := congrArg Prod.fst (h v)
  have h12 := congrArg (fun x : Flags => x.2.1) (h v)
  have h02 := congrArg (fun x : Flags => x.2.2) (h v)
  fin_cases p
  · change Sum.inl (v,0) ∈ activeEdges (trLabel L) m ↔ _
    have K : decide (Sum.inl (v,0) ∈ activeEdges (trLabel L) m) =
        (decide (L.port v 1 ∈ extSet L m) && decide (L.port v 2 ∈ extSet L m)) := h12
    have Kt : Sum.inl (v,0) ∈ activeEdges (trLabel L) m ↔
        L.port v 1 ∈ extSet L m ∧ L.port v 2 ∈ extSet L m := by
      simpa using congrArg (fun b => b = true) K
    rw [Kt]
    constructor
    · rintro ⟨hI,hJ⟩ k hk
      fin_cases k
      · exact (hk rfl).elim
      · exact hI
      · exact hJ
    · intro h'
      exact ⟨h' 1 (by decide),h' 2 (by decide)⟩
  · change Sum.inl (v,1) ∈ activeEdges (trLabel L) m ↔ _
    have K : decide (Sum.inl (v,1) ∈ activeEdges (trLabel L) m) =
        (decide (L.port v 0 ∈ extSet L m) && decide (L.port v 2 ∈ extSet L m)) := h02
    have Kt : Sum.inl (v,1) ∈ activeEdges (trLabel L) m ↔
        L.port v 0 ∈ extSet L m ∧ L.port v 2 ∈ extSet L m := by
      simpa using congrArg (fun b => b = true) K
    rw [Kt]
    constructor
    · rintro ⟨hI,hJ⟩ k hk
      fin_cases k
      · exact hI
      · exact (hk rfl).elim
      · exact hJ
    · intro h'
      exact ⟨h' 0 (by decide),h' 2 (by decide)⟩
  · change Sum.inl (v,2) ∈ activeEdges (trLabel L) m ↔ _
    have K : decide (Sum.inl (v,2) ∈ activeEdges (trLabel L) m) =
        (decide (L.port v 0 ∈ extSet L m) && decide (L.port v 1 ∈ extSet L m)) := h01
    have Kt : Sum.inl (v,2) ∈ activeEdges (trLabel L) m ↔
        L.port v 0 ∈ extSet L m ∧ L.port v 1 ∈ extSet L m := by
      simpa using congrArg (fun b => b = true) K
    rw [Kt]
    constructor
    · rintro ⟨hI,hJ⟩ k hk
      fin_cases k
      · exact hI
      · exact hJ
      · exact (hk rfl).elim
    · intro h'
      exact ⟨h' 0 (by decide),h' 1 (by decide)⟩

theorem active_lift (m : Patch V) (S : Finset V)
    (he : extSet L m = inside H S)
    (hi : ∀ v, intFlags L m v = interfaceWinner (extFlags L m v)) :
    activeEdges (trLabel L) m = inside (Tr L) (liftSet L S) := by
  ext f
  rcases f with ⟨v,p⟩|e
  · rw [intWinner_iff L m hi,inLift_internal,he]
  · have h : e ∈ extSet L m ↔ Sum.inr e ∈ activeEdges (trLabel L) m := by simp [extSet]
    rw [← h,he,inLift_external]

theorem active_ext_one (m : Patch V) (a : E) (he : extSet L m = {a})
    (hi : ∀ v, intFlags L m v = interfaceWinner (extFlags L m v)) :
    activeEdges (trLabel L) m = {Sum.inr a} := by
  ext f
  rcases f with ⟨v,p⟩|e
  · rw [intWinner_iff L m hi,he]
    simp only [Finset.mem_singleton,Sum.inl_ne_inr]
    have H' : ∃ i j : Fin 3, i ≠ p ∧ j ≠ p ∧ i ≠ j := by
      fin_cases p <;> decide
    obtain ⟨i,j,hI,hJ,hij⟩ := H'
    exact ⟨fun h => hij ((L.port v).injective ((h i hI).trans (h j hJ).symm)),False.elim⟩
  · have h : e ∈ extSet L m ↔ Sum.inr e ∈ activeEdges (trLabel L) m := by simp [extSet]
    rw [← h,he]
    simp

theorem literal_tight_external_tags (m : Patch V) (hm : minimal (trLabel L) m)
    (q : V → ℚ) (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1/6)
    (hb : geomBudget H q) (he : (extSet L m).Nonempty) (ht : trPrice q m = 1) :
    (∃ e : E, m = synthesis (trLabel L) {Sum.inr e}) ∨
      ∃ S, eligible H S ∧ (∑ v ∈ S, q v) + ((cut H S).card:ℚ)/6 = 1 ∧
        m = synthesis (trLabel L) (inside (Tr L) (liftSet L S)) := by
  obtain ⟨hc,hm'⟩ := tight_ext_class L m hm.1 q h0 h1 hb he ht
  have hs := cheapest_synthesis L m hm.1 (fun u => (hm' u.1).2 u.2)
  have hi : ∀ v, intFlags L m v = interfaceWinner (extFlags L m v) := fun v => (hm' v).1
  have hf (F : Finset E) (hh : baseMask L m = synthesis L F) : extSet L m = F := by
    unfold baseMask at hh
    simpa only [synthesis_edges] using congrArg (activeEdges L) hh
  rcases hc with ⟨e,he'⟩|⟨S,hS,hS',hS''⟩
  · exact Or.inl ⟨e,hs.trans (congrArg (synthesis (trLabel L)) (active_ext_one L m e (hf _ he') hi))⟩
  · exact Or.inr ⟨S,hS,hS',hs.trans (congrArg (synthesis (trLabel L)) (active_lift L m S (hf _ hS'') hi))⟩

theorem inTriBlock_internal (v w : V) (p : Fin 3) :
    Sum.inl (w,p) ∈ inside (Tr L) (triBlock v) ↔ w = v := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [(Tr L).loopless]; decide :
      0 < ((Tr L).ends (Sum.inl (w,p))).card)
    rcases u with ⟨x,j⟩
    exact ((in_trEnds_internal L x w j p).1 hu).1.symm.trans
      ((mem_triBlock v _).1 ((mem_inside_iff_endpoints _).1 h hu))
  · intro h; subst w
    exact inEdge_inside L v p

theorem inTriBlock_external (v : V) (e : E) :
    Sum.inr e ∉ inside (Tr L) (triBlock v) := by
  intro h
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp (H.loopless e)
  have heX : (x,extIndex L x e) ∈ (Tr L).ends (Sum.inr e) :=
    Finset.mem_map.mpr ⟨x,by simp [he],rfl⟩
  have heY : (y,extIndex L y e) ∈ (Tr L).ends (Sum.inr e) :=
    Finset.mem_map.mpr ⟨y,by simp [he],rfl⟩
  exact hxy (((mem_triBlock v _).1 ((mem_inside_iff_endpoints _).1 h heX)).trans
    ((mem_triBlock v _).1 ((mem_inside_iff_endpoints _).1 h heY)).symm)

theorem act_off_block (m : Patch V) (v : V)
    (hz : ∀ w, w ≠ v → ∀ j : Fin 3, m (w,j) = zeroMask) :
    ∀ w, w ≠ v → ∀ j : Fin 3, Sum.inl (w,j) ∉ activeEdges (trLabel L) m := by
  intro w hw j hh
  obtain ⟨⟨x,i⟩,_,hx⟩ := Finset.mem_biUnion.mp hh
  have hEnd := local_active_end (trLabel L) m (x,i) hx
  have hxv := (in_trEnds_internal L x w i j).1 hEnd |>.1
  subst x
  have hh' : localActive (trLabel L) m (w,i) =
      localActive (trLabel L) (fun _ => zeroMask) (w,i) := by
    simp [localActive,hz w hw i]
  rw [hh',local_active_zero] at hx
  exact Finset.not_mem_empty _ hx

def intActiveAt (f : Flags) (j : Fin 3) : Bool :=
  if j = 0 then f.2.1 else if j = 1 then f.2.2 else f.1

theorem intActiveAt_spec (m : Patch V) (v : V) (j : Fin 3) :
    intActiveAt (intFlags L m v) j = true ↔ Sum.inl (v,j) ∈ activeEdges (trLabel L) m := by
  fin_cases j
  · change decide (Sum.inl (v,0) ∈ activeEdges (trLabel L) m) = true ↔ _
    simp
  · change decide (Sum.inl (v,1) ∈ activeEdges (trLabel L) m) = true ↔ _
    simp
  · change decide (Sum.inl (v,2) ∈ activeEdges (trLabel L) m) = true ↔ _
    simp

theorem intFlagClass (f : Flags) (hf : singleEdgeOrTriangle f) :
    (∃ i : Fin 3, ∀ j : Fin 3, intActiveAt f j = true ↔ j=i) ∨ ∀ j, intActiveAt f j = true := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;>
    (first | exact of_decide_eq_true rfl | exact False.elim (by simp [singleEdgeOrTriangle,degree] at hf))

theorem literal_tight_empty_tags (m : Patch V) (hm : minimal (trLabel L) m)
    (q : V → ℚ) (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1/6)
    (he : extSet L m = ∅) (ht : trPrice q m = 1) :
    (∃ u, m = singleTrio u) ∨
    (∃ e : TrEdge V E, m = synthesis (trLabel L) {e}) ∨
      ∃ v, m = synthesis (trLabel L) (inside (Tr L) (triBlock v)) := by
  rcases no_ext_tight_class L m hm q h0 h1 he ht with h|⟨v,hv,hz,hch⟩
  · exact Or.inl h
  have hs : m = synthesis (trLabel L) (activeEdges (trLabel L) m) := by
    apply cheapest_synthesis L m hm.1
    rintro ⟨w,j⟩
    by_cases hw : w=v
    · subst w
      exact hch j
    · rw [hz w hw j]
      rfl
  have hout (e : E) : Sum.inr e ∉ activeEdges (trLabel L) m := by
    intro h
    have H' : e ∈ extSet L m := by simpa [extSet] using h
    simpa [he] using H'
  rcases intFlagClass _ hv with ⟨j,hj⟩|hall
  · refine Or.inr (Or.inl ⟨Sum.inl (v,j),hs.trans ?_⟩)
    apply congrArg (synthesis (trLabel L))
    ext x
    rcases x with ⟨w,i⟩|e
    · by_cases hw : w=v
      · subst w
        rw [← intActiveAt_spec L m v i,hj]
        simp
      · have ho := act_off_block L m v hz w hw i
        simp [ho,hw]
    · simp [hout]
  · refine Or.inr (Or.inr ⟨v,hs.trans ?_⟩)
    apply congrArg (synthesis (trLabel L))
    ext x
    rcases x with ⟨w,i⟩|e
    · rw [inTriBlock_internal]
      by_cases hw : w=v
      · subst w
        have h := (intActiveAt_spec L m v i).1 (hall i)
        simp [h]
      · simp [act_off_block L m v hz w hw i,hw]
    · simp [inTriBlock_external,hout]

theorem literal_tight_tags (m : Patch V) (hm : minimal (trLabel L) m)
    (q : V → ℚ) (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1/6)
    (hb : geomBudget H q) (ht : trPrice q m = 1) :
    (∃ u, m = singleTrio u) ∨
    (∃ e : TrEdge V E, m = synthesis (trLabel L) {e}) ∨
    (∃ v, m = synthesis (trLabel L) (inside (Tr L) (triBlock v))) ∨
      ∃ S, eligible H S ∧ (∑ v ∈ S, q v) + ((cut H S).card:ℚ)/6 = 1 ∧
        m = synthesis (trLabel L) (inside (Tr L) (liftSet L S)) := by
  by_cases he : (extSet L m).Nonempty
  · rcases literal_tight_external_tags L m hm q h0 h1 hb he ht with ⟨e,he⟩|h
    · exact Or.inr (Or.inl ⟨Sum.inr e,he⟩)
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases literal_tight_empty_tags L m hm q h0 h1 (Finset.not_nonempty_iff_eq_empty.mp he) ht
      with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

#print axioms literal_tight_tags
#print axioms literal_tight_external_tags
end
end TIR2.V81.Triangle
