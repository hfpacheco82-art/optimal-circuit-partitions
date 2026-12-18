import M08V88BuildPartition

namespace TIR2.V88.Separators

open TIR2.V57.Geometry TIR2.Amigo05.V70
variable {V I : Type*}
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} (L : SideLabels M)
variable {L} (N : Numbering (adj := adj))

/-- The two physical copies of an endpoint, with distinct owner bits. -/
noncomputable def endpointCopy (L : SideLabels M) (i : I) (v : V)
    (hv : Endpoint M i v) (bit : Bool) : Copy L := by
  classical
  refine ⟨v,fun j => if j = i then bit else L.side j v,?_⟩
  intro j hj
  have hne : j ≠ i := fun e => hj (e.symm ▸ hv)
  simp [hne]

@[simp] theorem endpointCopy_orig (i : I) (v : V) (hv : Endpoint M i v) (bit : Bool) :
    (endpointCopy L i v hv bit).orig = v := rfl

@[simp] theorem endpointCopy_bit (i : I) (v : V) (hv : Endpoint M i v) (bit : Bool) :
    (endpointCopy L i v hv bit).bits i = bit := by classical simp [endpointCopy]

theorem endpointCopy_unique (i : I) {v : V} (hv : Endpoint M i v)
    {x : Copy L} (h : x.orig = v) :
    endpointCopy L i v hv (x.bits i) = x := by
  classical
  apply Copy.ext' L (by simpa using h.symm)
  funext j
  by_cases e : j = i
  · subst j; simp
  · have neEP : ¬ Endpoint M j x.orig := fun hj => e (M.disjoint j i x.orig hj (h.symm ▸ hv))
    rw [x.fixed j neEP,h]
    simp [endpointCopy,e]

theorem defaultCopy_unique (v : V) (hv : ∀ i, ¬ Endpoint M i v)
    (x : Copy L) (hx : x.orig = v) : defaultCopy L v = x := by
  apply Copy.ext' L hx.symm
  funext i
  simpa [defaultCopy,copyAt,hx] using (x.fixed i (hx.symm ▸ hv i)).symm

theorem piece_star (v : V) (hv : ∀ i, ¬ Endpoint M i v) :
    pieceMask N L (defaultCopy L v).bits v = starMask := by
  classical
  have x := pieceMask_present N (defaultCopy L v).bits (defaultCopy L v) rfl
  change pieceMask N L (defaultCopy L v).bits v = _ at x
  simpa [colAt_unselected N (defaultCopy L v) hv,buildMask] using x

theorem build_corner (p a b : Fin 3) (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b) :
    (buildMask (decide (0 = p ∨ 0 = a)) (decide (1 = p ∨ 1 = a))
      (decide (2 = p ∨ 2 = a))) = corner b := by
  fin_cases p <;> fin_cases a <;> fin_cases b <;> simp_all <;> decide

theorem piece_corner_pair (sym : Symmetric adj) (irrefl : Irreflexive adj) (i : I) (v : V)
    (hv : Endpoint M i v) :
    ∃ a b : Fin 3, a ≠ b ∧ a ≠ spliceIdx N sym i v hv ∧ b ≠ spliceIdx N sym i v hv ∧
      pieceMask N L (endpointCopy L i v hv false).bits v = corner a ∧
      pieceMask N L (endpointCopy L i v hv true).bits v = corner b := by
  classical
  let f := endpointCopy L i v hv false
  let t := endpointCopy L i v hv true
  obtain ⟨p,a,b,hpa,hpb,hab,hcol,hp,ha,hb⟩ := colAt_endpoint N irrefl sym f i (by exact hv)
  have he : p = spliceIdx N sym i v hv := (spliceIdx_unique N sym irrefl i v hv p).mp hp
  have br (j : Fin 3) (hn : ¬ Endpoint M i (N.nbr v j)) :
      colAt N t j ↔ ¬ colAt N f j := by
    have H₁ := goodAt_endpoint L f i hv (adjPort N v j)
    have H₂ := goodAt_endpoint L t i hv (adjPort N v j)
    change colAt N f j ↔ _ at H₁
    change colAt N t j ↔ _ at H₂
    simp [f,t,hn] at H₁ H₂
    rw [H₁,H₂]
    cases L.side i (N.nbr v j) <;> decide
  have th (j : Fin 3) : colAt N t j ↔ j = p ∨ j = b := by
    by_cases hj : j = p
    · subst j
      exact iff_of_true ((goodAt_endpoint L t i hv (adjPort N v p)).mpr (.inl hp)) (.inl rfl)
    · have hnot : ¬ Endpoint M i (N.nbr v j) :=
        fun e => hj (((spliceIdx_unique N sym irrefl i v hv j).mp e).trans he.symm)
      rw [br j hnot,hcol,or_iff_right hj,or_iff_right hj]
      have htri : j = p ∨ j = a ∨ j = b := by
        fin_cases p <;> fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all
      exact ⟨fun h => (htri.resolve_left hj).resolve_left h,fun hh h => hab (h.symm.trans hh)⟩
  refine ⟨b,a,hab.symm,(he ▸ hpb.symm),(he ▸ hpa.symm),?_ ,?_⟩
  · change pieceMask N L f.bits f.orig = corner b
    rw [pieceMask_present N f.bits f rfl]
    have eq (j : Fin 3) : decide (colAt N f j) = decide (j = p ∨ j = a) := by simp [hcol]
    simp only [eq]
    exact build_corner p a b hpa hpb hab
  · change pieceMask N L t.bits t.orig = corner a
    rw [pieceMask_present N t.bits t rfl]
    have eq (j : Fin 3) : decide (colAt N t j) = decide (j = p ∨ j = b) := by simp [th]
    simp only [eq]
    exact build_corner p b a hpb hpa hab.symm

section Finite
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

abbrev PieceIndex (L : SideLabels M) := {b : I → Bool // b ∈ seen L Finset.univ}

abbrev TrioIndex (M : SplitSpec (I := I) adj) := {v : V // ∀ i, ¬ Endpoint M i v}

noncomputable instance : Fintype (TrioIndex M) := by
  classical
  exact Fintype.ofFinite _

abbrev AllIndex (L : SideLabels M) := PieceIndex L ⊕ (I ⊕ TrioIndex M)

noncomputable def allColumn (sym : Symmetric adj) : AllIndex L → V → Mask
  | .inl b => pieceMask N L b.val
  | .inr (.inl i) => DMask (M := M) N sym i
  | .inr (.inr u) => TMask u.val

theorem bitVec_mem (x : Copy L) : x.bits ∈ seen L Finset.univ := by
  have ht : trim Finset.univ x.bits = x.bits := by funext j; simp [trim]
  exact (seen_mem L).mpr ⟨x,ht⟩

theorem seenVec_exists (b : PieceIndex L) : ∃ x : Copy L, x.bits = b.val := by
  obtain ⟨x,hx⟩ := (seen_mem L).mp b.property
  have ht : trim Finset.univ x.bits = x.bits := by funext j; simp [trim]
  exact ⟨x,ht.symm.trans hx⟩

noncomputable def idxOf (x : Copy L) : AllIndex L :=
  .inl ⟨x.bits,bitVec_mem x⟩

theorem allColumn_cover (sym : Symmetric adj) (irrefl : Irreflexive adj) (v : V) (j : Fin 4) :
    ∃! c : AllIndex L, hasPoint (allColumn N sym c v) j = true := by
  classical
  let C := allColumn (L := L) N sym
  by_cases hx : ∃ i, Endpoint M i v
  · obtain ⟨i,hi⟩ := hx
    let x := endpointCopy L i v hi false
    let y := endpointCopy L i v hi true
    let u : AllIndex L := .inr (.inl i)
    obtain ⟨a,b,hab,ha,hb,hmx,hmy⟩ := piece_corner_pair (L := L) N sym irrefl i v hi
    let p := spliceIdx N sym i v hi
    have classify (c : AllIndex L) (hc : hasPoint (C c v) j = true) :
        (c = u ∧ (j.val = p.val ∨ j.val = 3)) ∨
        (c = idxOf x ∧ j.val = a.val) ∨ (c = idxOf y ∧ j.val = b.val) := by
      rcases c with bb | i'|w
      · change hasPoint (pieceMask N L bb.val v) j = true at hc
        by_cases e : ∃ z : Copy L, z.orig = v ∧ z.bits = bb.val
        · obtain ⟨z,hz,hbb⟩ := e
          have hcopy := endpointCopy_unique i hi hz (x := z)
          cases h' : z.bits i
          · have hh : bb.val = x.bits := hbb.symm.trans (congrArg Copy.bits (by simpa [x,h'] using hcopy)).symm
            right; left
            have heq : Sum.inl bb = idxOf x := congrArg Sum.inl (Subtype.ext hh)
            rw [hh,hmx,hasPoint_corner] at hc
            exact ⟨heq,hc⟩
          · have hh : bb.val = y.bits := hbb.symm.trans (congrArg Copy.bits (by simpa [y,h'] using hcopy)).symm
            right; right
            have heq : Sum.inl bb = idxOf y := congrArg Sum.inl (Subtype.ext hh)
            rw [hh,hmy,hasPoint_corner] at hc
            exact ⟨heq,hc⟩
        · simp [pieceMask_absent N bb.val v e] at hc
      · change hasPoint (DMask (M := M) N sym i' v) j = true at hc
        by_cases e : Endpoint M i' v
        · have eq := M.disjoint i' i v e hi
          subst i'
          exact .inl ⟨rfl,by simpa [p,DMask_here N sym i v hi] using hc⟩
        · simp [DMask_off N sym i' v e] at hc
      · change hasPoint (TMask w.val v) j = true at hc
        have hne : v ≠ w.val := fun h => w.property i (h ▸ hi)
        simp [TMask,hne] at hc
    have live_x : hasPoint (C (idxOf x) v) j = true ↔ j.val = a.val := by
      change hasPoint (pieceMask N L x.bits v) j = true ↔ _
      rw [hmx,hasPoint_corner]
    have live_y : hasPoint (C (idxOf y) v) j = true ↔ j.val = b.val := by
      change hasPoint (pieceMask N L y.bits v) j = true ↔ _
      rw [hmy,hasPoint_corner]
    have live_u : hasPoint (C u v) j = true ↔ j.val = p.val ∨ j.val = 3 := by
      change hasPoint (DMask (M := M) N sym i v) j = true ↔ _
      rw [DMask_here N sym i v hi,hasPoint_dlocal]
    have hpa : a.val ≠ p.val := fun h => ha (Fin.ext h)
    have hpb : b.val ≠ p.val := fun h => hb (Fin.ext h)
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have tri : (j.val = p.val ∨ j.val = 3) ∨ j.val = a.val ∨ j.val = b.val := by
      have ha₄ := a.isLt
      have hb₄ := b.isLt
      have hp₄ := p.isLt
      have hj₄ := j.isLt
      omega
    rcases tri with h|h|h
    · refine ⟨u,live_u.mpr h,?_⟩
      intro c hc
      rcases classify c hc with ⟨rfl,_⟩|⟨_,H⟩|⟨_,H⟩ <;> first | rfl | omega
    · refine ⟨idxOf x,live_x.mpr h,?_⟩
      intro c hc
      rcases classify c hc with ⟨_,H⟩|⟨rfl,_⟩|⟨_,H⟩ <;> first | rfl | omega
    · refine ⟨idxOf y,live_y.mpr h,?_⟩
      intro c hc
      rcases classify c hc with ⟨_,H⟩|⟨_,H⟩|⟨rfl,_⟩ <;> first | rfl | omega
  · push_neg at hx
    let t : AllIndex L := .inr (.inr ⟨v,hx⟩)
    let x := defaultCopy L v
    have classify (c : AllIndex L) (hc : hasPoint (C c v) j = true) :
        (c = t ∧ j.val ≠ 3) ∨ (c = idxOf x ∧ j.val = 3) := by
      rcases c with bb|i|w
      · change hasPoint (pieceMask N L bb.val v) j = true at hc
        by_cases e : ∃ z : Copy L, z.orig = v ∧ z.bits = bb.val
        · obtain ⟨z,hz,hb⟩ := e
          have eq := defaultCopy_unique v hx z hz
          have hh : bb.val = x.bits := hb.symm.trans (congrArg Copy.bits eq).symm
          rw [hh,piece_star N v hx,hasPoint_star] at hc
          exact .inr ⟨congrArg Sum.inl (Subtype.ext hh),hc⟩
        · simp [pieceMask_absent N bb.val v e] at hc
      · change hasPoint (DMask (M := M) N sym i v) j = true at hc
        simp [DMask_off N sym i v (hx i)] at hc
      · by_cases eq : v = w.val
        · have h : w = ⟨v,hx⟩ := Subtype.ext eq.symm
          subst w
          change hasPoint (TMask v v) j = true at hc
          exact .inl ⟨rfl,by simpa [TMask] using hc⟩
        · change hasPoint (TMask w.val v) j = true at hc
          simp [TMask,eq] at hc
    by_cases h : j.val = 3
    · refine ⟨idxOf x,?_ ,fun c hc => ?_⟩
      · change hasPoint (pieceMask N L x.bits v) j = true
        rwa [piece_star N v hx,hasPoint_star]
      · rcases classify c hc with ⟨_,h'⟩|⟨rfl,_⟩
        · exact (h' h).elim
        · rfl
    · refine ⟨t,?_ ,fun c hc => ?_⟩
      · change hasPoint (TMask v v) j = true
        simpa [TMask] using h
      · rcases classify c hc with ⟨rfl,_⟩|⟨_,h'⟩
        · rfl
        · exact (h h').elim

end Finite
#print axioms piece_corner_pair
#print axioms allColumn_cover
end TIR2.V88.Separators
