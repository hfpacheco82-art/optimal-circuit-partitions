import CP07V99Compression

open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99
set_option linter.unusedSectionVars false

/-- At one vertex the three edge flags and one corner bit are independent coordinates. -/
def localCoordinates : Mask ≃ ((Fin 3 → Bool) × Bool) where
  toFun m := (flagAt m,m.2.2.1)
  invFun u :=
    let x := u.1 0
    let y := u.1 1
    let z := u.1 2
    let t := u.2
    let s := xor x (xor y z)
    (xor y (xor s t),xor x (xor s t),t,s)
  left_inv := by
    rintro ⟨a,b,c,u⟩
    cases a <;> cases b <;> cases c <;> cases u <;> decide
  right_inv := by
    rintro ⟨f,t⟩
    apply Prod.ext
    · funext i
      change flagAt _ i = f i
      have h : ∀ a b c t : Bool, ∀ i : Fin 3,
          let s := xor a (xor b c)
          flagAt (xor b (xor s t),xor a (xor s t),t,s) i =
            (if i=0 then a else if i=1 then b else c) := by decide
      have hh := h (f 0) (f 1) (f 2) t i
      fin_cases i <;> exact hh
    · rfl

theorem localCoordinates_flags (f : Fin 3 → Bool) (b : Bool) :
    flagAt (localCoordinates.symm (f,b)) = f :=
  congrArg Prod.fst (localCoordinates.apply_symm_apply (f,b))

theorem localCoordinates_corner (f : Fin 3 → Bool) (b : Bool) :
    (localCoordinates.symm (f,b)).2.2.1 = b := rfl

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (S : Finset V)

abbrev InnerEdge (G : Network V E) (S : Finset V) := {e : E // e ∈ inside G S}
abbrev IndepCoords (G : Network V E) (S : Finset V) :=
  (InnerEdge G S → Bool) × (Components G S → Bool) × ({v : V // v ∈ S} → Bool)

noncomputable def edgeOfCoords (i : InnerEdge G S → Bool) (q : Components G S → Bool)
    (e : E) : Bool := by
  classical
  by_cases h : ∃ x : OutsidePoint S, x.val ∈ G.ends e
  · exact q (Quot.mk _ (Classical.choose h))
  · exact i ⟨e,(mem_inside_iff_endpoints G).mpr (fun v hv => by
      by_contra hv'; exact h ⟨⟨v,hv'⟩,hv⟩)⟩

theorem edgeOfCoords_outside (i : InnerEdge G S → Bool) (q : Components G S → Bool)
    (e : E) (x : OutsidePoint S) (hx : x.val ∈ G.ends e) :
    edgeOfCoords S i q e = q (Quot.mk _ x) := by
  unfold edgeOfCoords
  have h : ∃ x : OutsidePoint S, x.val ∈ G.ends e := ⟨x,hx⟩
  rw [dif_pos h]
  exact congrArg q (Quot.sound ⟨e,Classical.choose_spec h,hx⟩)

theorem edgeOfCoords_inside (i : InnerEdge G S → Bool) (q : Components G S → Bool)
    (e : InnerEdge G S) :
    edgeOfCoords S i q e.val = i e := by
  unfold edgeOfCoords
  have h : ¬∃ x : OutsidePoint S, x.val ∈ G.ends e.val := fun ⟨x,hx⟩ =>
    x.property ((mem_inside_iff_endpoints G).mp e.property hx)
  rw [dif_neg h]

noncomputable def liftCoords (u : IndepCoords G S) : V → Mask :=
  fun v => if h : v ∈ S then
    localCoordinates.symm (fun p => edgeOfCoords S u.1 u.2.1 (L.port v p),u.2.2 ⟨v,h⟩)
  else
    starMask (u.2.1 (Quot.mk _ ⟨v,h⟩))

theorem liftCoords_stars (u : IndepCoords G S) : OnlyStars S (liftCoords L S u) := by
  intro v hv; simp [liftCoords,hv,starMask]

theorem liftCoords_flag (u : IndepCoords G S) (v : V) (p : Fin 3) :
    flagAt (liftCoords L S u v) p = edgeOfCoords S u.1 u.2.1 (L.port v p) := by
  by_cases h : v ∈ S
  · simp only [liftCoords,dif_pos h,localCoordinates_flags]
  · have he : v ∈ G.ends (L.port v p) := by
      apply (mem_ports G v _).mp
      rw [← L.onboard v]
      exact Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩
    rw [liftCoords,dif_neg h,flagAt_starMask,edgeOfCoords_outside _ _ _ _ ⟨v,h⟩ he]

theorem liftCoords_coherent (u : IndepCoords G S) : coherent L (liftCoords L S u) := by
  intro e v hv w hw
  obtain ⟨p,hp⟩ := port_onto L v e ((mem_ports G v e).mpr hv)
  obtain ⟨q,hq⟩ := port_onto L w e ((mem_ports G w e).mpr hw)
  have Vh : e ∈ localActive L (liftCoords L S u) v ↔ edgeOfCoords S u.1 u.2.1 e = true := by
    rw [← hp,mem_localActive_flag,liftCoords_flag]
  have Wh : e ∈ localActive L (liftCoords L S u) w ↔ edgeOfCoords S u.1 u.2.1 e = true := by
    rw [← hq,mem_localActive_flag,liftCoords_flag]
  exact Vh.trans Wh.symm

def extractCoords (m : OriginalRelations L S) : IndepCoords G S :=
  (fun e => decide (e.val ∈ activeEdges L m.val), (compress L S m).2, fun v => (m.val v.val).2.2.1)

theorem activeEdges_flag (m : V → Mask) (hm : coherent L m) (v : V) (p : Fin 3) :
    decide (L.port v p ∈ activeEdges L m) = flagAt (m v) p := by
  have he : L.port v p ∈ ports G v := by
    rw [← L.onboard v]
    exact Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩
  have HH := Finset.ext_iff.mp (active_inter_eq L m hm v) (L.port v p)
  simp only [Finset.mem_inter,he,and_true,mem_localActive_flag] at HH
  exact Bool.eq_iff_iff.mpr (by simpa using HH)

theorem extract_outside_flag (m : OriginalRelations L S) (v : V) (p : Fin 3) :
    edgeOfCoords S (extractCoords L S m).1 (extractCoords L S m).2.1 (L.port v p) =
      flagAt (m.val v) p := by
  let e := L.port v p
  by_cases hI : e ∈ inside G S
  · exact (edgeOfCoords_inside S _ _ ⟨e,hI⟩).trans (activeEdges_flag L _ m.property.1 v p)
  · have hnot : ¬∀ w ∈ G.ends e, w ∈ S :=
      fun h => hI ((mem_inside_iff_endpoints G).mpr h)
    push_neg at hnot
    obtain ⟨w,hw,hwS⟩ := hnot
    obtain ⟨q,hq⟩ := port_onto L w e ((mem_ports G w e).mpr hw)
    change edgeOfCoords S _ _ e = _
    rw [edgeOfCoords_outside S _ _ e ⟨w,hwS⟩ hw]
    change (m.val w).2.2.2 = _
    have H := activeEdges_flag L _ m.property.1 w q
    rw [hq] at H
    rw [← activeEdges_flag L _ m.property.1 v p]
    have hwf : flagAt (m.val w) q = (m.val w).2.2.2 := by
      conv_lhs => rw [m.property.2 w hwS]
      exact flagAt_starMask _ _
    exact hwf.symm.trans H.symm

theorem lift_extract (m : OriginalRelations L S) :
    liftCoords L S (extractCoords L S m) = m.val := by
  funext v
  by_cases h : v ∈ S
  · unfold liftCoords
    rw [dif_pos h]
    apply localCoordinates.injective
    rw [localCoordinates.apply_symm_apply]
    apply Prod.ext
    · funext p
      exact extract_outside_flag L S m v p
    · rfl
  · simpa [liftCoords,h,extractCoords,compress] using (m.property.2 v h).symm

theorem extract_lift (u : IndepCoords G S) :
    extractCoords L S ⟨liftCoords L S u,liftCoords_coherent L S u,liftCoords_stars L S u⟩ = u := by
  have HB (e : InnerEdge G S) : decide (e.val ∈ activeEdges L (liftCoords L S u)) = u.1 e := by
    have Hne : (G.ends e.val).Nonempty := Finset.card_pos.mp (by rw [G.loopless]; decide)
    obtain ⟨v,hv⟩ := Hne
    obtain ⟨p,hp⟩ := port_onto L v e.val ((mem_ports G v e.val).mpr hv)
    rw [← hp,activeEdges_flag L _ (liftCoords_coherent L S u),liftCoords_flag,hp]
    exact edgeOfCoords_inside S _ _ e
  apply Prod.ext
  · funext e; exact HB e
  · apply Prod.ext
    · funext c; refine Quot.inductionOn c ?_
      intro x
      simp [extractCoords,compress,liftCoords,x.property,starMask]
    · funext v
      simp [extractCoords,liftCoords,v.property,localCoordinates_corner]

/-- The kernel coordinates of the physical compression are exactly the independent
bits on selected vertices, internal edges, and exterior components. -/
noncomputable def physicalCoordinatesEquiv : OriginalRelations L S ≃ IndepCoords G S where
  toFun := extractCoords L S
  invFun u := ⟨liftCoords L S u,liftCoords_coherent L S u,liftCoords_stars L S u⟩
  left_inv m := Subtype.ext (lift_extract L S m)
  right_inv := extract_lift L S

noncomputable instance finComponents : Fintype (Components G S) := by
  classical
  exact Fintype.ofSurjective (Quot.mk (extAdj G S)) Quot.mk_surjective

theorem card_kernel_coordinates [Fintype (OriginalRelations L S)] :
    Fintype.card (OriginalRelations L S) =
      2^(S.card + (inside G S).card + Fintype.card (Components G S)) := by
  classical
  rw [Fintype.card_congr (physicalCoordinatesEquiv L S)]
  simp [IndepCoords,Fintype.card_fun,pow_add,mul_assoc,mul_left_comm,mul_comm]

/-- Port-count consequences once each exterior component has been assigned its
two distinct boundary ports. -/
theorem compressed_size_bounds {k e c : Nat} (h : 2*c ≤ 3*k-2*e) (he : 2*e ≤ 3*k) :
    k+e+c ≤ (5*k)/2 ∧ 4*k+c ≤ (11*k)/2 := by omega

end TIR2.CP07.V99
