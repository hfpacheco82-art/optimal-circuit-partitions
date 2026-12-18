import AM11V98OverlapReach

namespace TIR2.V88.Separators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.CP07.V96
open Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)

abbrev RegionMarker (V I : Type*) := (I → Bool) ⊕ (I ⊕ V)

def liftMarker (S C : Finset I) (b : {i // i ∈ S} → Bool) : I → Bool :=
  fun i => if h : i ∈ S then if i ∈ C then b ⟨i,h⟩ else false else false

def marker (S T : Finset I) : SelectIndex M L S → RegionMarker V I
  | .inl b => .inl (liftMarker S (S ∩ T) b.val)
  | .inr (.inl i) => if i.val ∈ T then .inr (.inl i.val)
      else .inl (seamRegion L (S ∩ T) i.val)
  | .inr (.inr v) => if h : ∃ i ∈ T, Endpoint M i v.val then
      .inl (seamRegion L (S ∩ T) h.choose) else .inr (.inr v.val)

def markerBoth (A B : Finset I) : SelectIndex M L A ⊕ SelectIndex M L B → RegionMarker V I :=
  Sum.elim (marker M L A B) (marker M L B A)

theorem marker_cell (S T : Finset I) (x : Copy L) :
    marker M L S T (cell M L S x) = .inl (trim (S ∩ T) x.bits) := by
  apply congrArg Sum.inl
  funext i
  by_cases hi : i ∈ S <;> simp [cell,idxOf,projectCopy,liftMarker,trim,hi]

theorem marker_residual_common (S T : Finset I) (i : I) (hS : i ∈ S) (hT : i ∈ T) :
    marker M L S T (residual M L S i hS) = .inr (.inl i) := by simp [marker,residual,hT]

theorem marker_residual_exclusive (S T : Finset I) (i : I) (hS : i ∈ S) (hT : i ∉ T) :
    marker M L S T (residual M L S i hS) = .inl (seamRegion L (S ∩ T) i) := by
  simp [marker,residual,hT]

theorem marker_trio_common (S T : Finset I) (v : V)
    (hS : ∀ i ∈ S, ¬ Endpoint M i v) (hT : ∀ i ∈ T, ¬ Endpoint M i v) :
    marker M L S T (localTrio M L S v hS) = .inr (.inr v) := by
  have hn : ¬ ∃ i ∈ T, Endpoint M i v := fun ⟨i,hi,he⟩ => hT i hi he
  simp [marker,localTrio,hn]

theorem marker_trio_exclusive (S T : Finset I) (v : V)
    (hS : ∀ i ∈ S, ¬ Endpoint M i v) (i : I) (hi : i ∈ T) (he : Endpoint M i v) :
    marker M L S T (localTrio M L S v hS) = .inl (seamRegion L (S ∩ T) i) := by
  have H : ∃ j ∈ T, Endpoint M j v := ⟨i,hi,he⟩
  have hh : H.choose = i := M.disjoint _ _ _ H.choose_spec.2 he
  simp [marker,localTrio,H,hh]

theorem trim_same_at_nonendpoint (C : Finset I) {x y : Copy L} (h : x.orig = y.orig)
    (hx : ∀ i ∈ C, ¬ Endpoint M i x.orig) : trim C x.bits = trim C y.bits := by
  apply trim_eq_iff.mpr
  intro i hi
  rw [x.fixed i (hx i hi),y.fixed i (h ▸ hx i hi),h]

theorem endpoint_trim_region (sym : Symmetric adj) (C : Finset I) (i : I)
    (hi : i ∉ C) (x : Copy L) (hx : Endpoint M i x.orig) :
    trim C x.bits = seamRegion L C i := by
  apply trim_eq_iff.mpr
  intro j hj
  have ne : j ≠ i := fun h => hi (h ▸ hj)
  have he : ¬ Endpoint M j x.orig := fun h => ne (M.disjoint j i _ h hx)
  have hl : ¬ Endpoint M j (M.left i) := fun h => ne (M.disjoint j i _ h (.inl rfl))
  rw [x.fixed j he]
  change _ = (bridgeCopy L i false).bits j
  rw [show (bridgeCopy L i false).bits j = L.side j (M.left i) by simp [bridgeCopy,ne]]
  obtain e|e := hx
  · rw [e]
  · have H := L.same j x.orig (M.left i) he hl (e ▸ sym (M.edge i).1)
    exact H

theorem residual_or_cell (S : Finset I) (v : V) (i : I) (he : Endpoint M i v)
    (hi : i ∈ S) (j : Fin 4) :
    chosenOwner M L N sym irr S (v,j) = residual M L S i hi ∨
      ∃ x : Copy L, x.orig = v ∧ chosenOwner M L N sym irr S (v,j) = cell M L S x := by
  have hc := (chosenOwner_iff M L N sym irr S (v,j) (chosenOwner M L N sym irr S (v,j))).mp rfl
  generalize hx : chosenOwner M L N sym irr S (v,j) = c at hc ⊢
  cases c with
  | inl b =>
    change hasPoint (pieceMask N _ b.val v) j = true at hc
    have H : ∃ x : Copy (restricted M L S), x.orig = v ∧ x.bits = b.val := by
      by_contra hn
      rw [pieceMask_absent N b.val v hn] at hc
      have hh : ∀ j : Fin 4, hasPoint zeroMask j = false := by decide
      rw [hh] at hc
      contradiction
    obtain ⟨y,hy,hb⟩ := H
    obtain ⟨x,hx⟩ := projectCopy_surjective M L (· ∈ S) y
    refine Or.inr ⟨x,(congrArg Copy.orig hx).trans hy,?_⟩
    change Sum.inl b = cell M L S x
    apply congrArg Sum.inl
    apply Subtype.ext
    exact hb.symm.trans (congrArg Copy.bits hx).symm
  | inr d =>
    rcases d with d|a
    · change hasPoint (DMask N sym d v) j = true at hc
      have hed : Endpoint M d.val v := by
        by_contra hh
        rw [DMask_off N sym d v ((endpoint_restrict M (· ∈ S) d v).not.mpr hh)] at hc
        have h0 : ∀ j : Fin 4, hasPoint zeroMask j = false := by decide
        rw [h0] at hc
        contradiction
      exact Or.inl (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (M.disjoint _ _ _ hed he)))
    · change hasPoint (TMask a.val v) j = true at hc
      by_cases h : v = a.val
      · exact (a.property ⟨i,hi⟩ (h ▸ he)).elim
      · simp [TMask,h] at hc

theorem marker_for_own_exclusive (S T : Finset I) (v : V) (i : I)
    (he : Endpoint M i v) (hS : i ∈ S) (hT : i ∉ T) (j : Fin 4) :
    marker M L S T (chosenOwner M L N sym irr S (v,j)) =
      .inl (seamRegion L (S ∩ T) i) := by
  obtain H|⟨x,hx,ho⟩ := residual_or_cell M L N sym irr S v i he hS j
  · rw [H,marker_residual_exclusive M L S T i hS hT]
  · rw [ho,marker_cell M L S T x,
      endpoint_trim_region M L sym _ i (fun h => hT (Finset.mem_inter.mp h).2) x (hx.symm ▸ he)]

theorem marker_for_other_exclusive (S T : Finset I) (v : V) (i : I)
    (he : Endpoint M i v) (hS : i ∉ S) (hT : i ∈ T) (j : Fin 4) :
    marker M L S T (chosenOwner M L N sym irr S (v,j)) =
      .inl (seamRegion L (S ∩ T) i) := by
  have H : ∀ k ∈ S, ¬ Endpoint M k v := fun k h hk => hS ((M.disjoint k i _ hk he) ▸ h)
  by_cases hj : j.val = 3
  · have HJ : j = 3 := Fin.ext hj
    subst j
    have e : chosenOwner M L N sym irr S (v,3) = cell M L S (defaultCopy L v) :=
      cell_star M L N sym irr S (defaultCopy L v) (fun k hk hm => H k hm hk)
    rw [e,
      marker_cell M L S T (defaultCopy L v),
      endpoint_trim_region M L sym _ i (fun h => hS (Finset.mem_inter.mp h).1) (defaultCopy L v) he]
  · let jj : Fin 3 := ⟨j.val, by have := j.isLt; omega⟩
    have e : j = jj.castSucc := Fin.ext rfl
    rw [e, trio_corner M L N sym irr S v H jj,marker_trio_exclusive M L S T v H i hT he]

-- With a common endpoint, the exact corner (not just a Boolean parity)
-- identifies the same retained side in both physical partitions.
theorem marker_at_common_endpoint (S T : Finset I) (v : V) (i : I)
    (he : Endpoint M i v) (hS : i ∈ S) (hT : i ∈ T) (j : Fin 4) :
    marker M L S T (chosenOwner M L N sym irr S (v,j)) =
    marker M L T S (chosenOwner M L N sym irr T (v,j)) := by
  obtain H|⟨x,hx,ho⟩ := residual_or_cell M L N sym irr S v i he hS j
  · have hh := (chosenOwner_iff M L N sym irr S (v,j) (residual M L S i hS)).mp H
    have HT : chosenOwner M L N sym irr T (v,j) = residual M L T i hT := by
      apply (chosenOwner_iff M L N sym irr T _ _).mpr
      change hasPoint (DMask N sym (⟨i,hT⟩ : {k // k ∈ T}) v) j = true
      change hasPoint (DMask N sym (⟨i,hS⟩ : {k // k ∈ S}) v) j = true at hh
      rwa [restrict_residual M (· ∈ T) N sym ⟨i,hT⟩ v,
          ← restrict_residual M (· ∈ S) N sym ⟨i,hS⟩ v]
    rw [H,HT,marker_residual_common M L S T i hS hT,marker_residual_common M L T S i hT hS]
  · subst v
    have HH : chosenOwner M L N sym irr T (x.orig,j) = cell M L T x := by
      apply (chosenOwner_iff M L N sym irr T _ _).mpr
      have h := (chosenOwner_iff M L N sym irr S _ _).mp ho
      change hasPoint (pieceMask N (restricted M L S) _ x.orig) j = true at h
      change hasPoint (pieceMask N (restricted M L T) _ x.orig) j = true
      rwa [projected_mask_active M L (· ∈ T) N x he hT,
        ← projected_mask_active M L (· ∈ S) N x he hS]
    rw [ho,HH,marker_cell M L S T x,marker_cell M L T S x,Finset.inter_comm]

theorem markers_aligned (S T : Finset I) (p : V × Fin 4) :
    marker M L S T (chosenOwner M L N sym irr S p) =
    marker M L T S (chosenOwner M L N sym irr T p) := by
  obtain ⟨v,j⟩ := p
  by_cases H : ∃ i ∈ S, Endpoint M i v
  · obtain ⟨i,hS,he⟩ := H
    by_cases hT : i ∈ T
    · exact marker_at_common_endpoint M L N sym irr S T v i he hS hT j
    · rw [marker_for_own_exclusive M L N sym irr S T v i he hS hT j,
          marker_for_other_exclusive M L N sym irr T S v i he hT hS j,Finset.inter_comm]
  · by_cases H' : ∃ i ∈ T, Endpoint M i v
    · obtain ⟨i,hT,he⟩ := H'
      have hS : i ∉ S := fun h => H ⟨i,h,he⟩
      rw [marker_for_own_exclusive M L N sym irr T S v i he hT hS j,
          marker_for_other_exclusive M L N sym irr S T v i he hS hT j,Finset.inter_comm]
    · have hS : ∀ i ∈ S, ¬ Endpoint M i v := fun i h he => H ⟨i,h,he⟩
      have hT : ∀ i ∈ T, ¬ Endpoint M i v := fun i h he => H' ⟨i,h,he⟩
      by_cases hj : j.val = 3
      · have ej : j = 3 := Fin.ext hj
        subst j
        have E : chosenOwner M L N sym irr S (v,3) = cell M L S (defaultCopy L v) :=
          cell_star M L N sym irr S (defaultCopy L v) (fun k hk hm => hS k hm hk)
        have F : chosenOwner M L N sym irr T (v,3) = cell M L T (defaultCopy L v) :=
          cell_star M L N sym irr T (defaultCopy L v) (fun k hk hm => hT k hm hk)
        rw [E,F,
            marker_cell M L S T (defaultCopy L v),marker_cell M L T S (defaultCopy L v),Finset.inter_comm]
      · let jj : Fin 3 := ⟨j.val, by have := j.isLt; omega⟩
        have e : j = jj.castSucc := Fin.ext rfl
        rw [e,trio_corner M L N sym irr S v hS jj,trio_corner M L N sym irr T v hT jj,
          marker_trio_common M L S T v hS hT,marker_trio_common M L T S v hT hS]

theorem marker_of_equal_overlap (S T : Finset I) {a b : SelectIndex M L S ⊕ SelectIndex M L T}
    (h : overlap M L N sym irr S T a = overlap M L N sym irr S T b) :
    markerBoth M L S T a = markerBoth M L S T b := by
  have hr := Quotient.exact h
  change Relation.EqvGen (Step (Sum.inl ∘ chosenOwner M L N sym irr S)
    (Sum.inr ∘ chosenOwner M L N sym irr T)) a b at hr
  clear h
  induction hr with
  | rel x y h =>
    obtain ⟨p,rfl,rfl⟩ := h
    exact markers_aligned M L N sym irr S T p
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihj ihk => exact ihj.trans ihk

#print axioms markers_aligned
#print axioms marker_of_equal_overlap
end
end TIR2.V88.Separators
