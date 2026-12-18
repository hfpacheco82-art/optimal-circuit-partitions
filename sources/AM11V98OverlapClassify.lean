import AM11V98OverlapMarkers

namespace TIR2.V88.Separators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.CP07.V96
open Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)
variable (A B : Finset I)

abbrev ChosenPair := SelectIndex M L A ⊕ SelectIndex M L B

theorem swap_overlap {a b : ChosenPair M L A B}
    (h : overlap M L N sym irr A B a = overlap M L N sym irr A B b) :
    overlap M L N sym irr B A a.swap = overlap M L N sym irr B A b.swap := by
  have hr := Quotient.exact h
  change Relation.EqvGen (Step (Sum.inl ∘ chosenOwner M L N sym irr A)
    (Sum.inr ∘ chosenOwner M L N sym irr B)) a b at hr
  clear h
  induction hr with
  | rel x y h =>
    obtain ⟨p,rfl,rfl⟩ := h
    exact (occ_link M L N sym irr B A p).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem swap_overlap_iff {a b : ChosenPair M L A B} :
    overlap M L N sym irr A B a = overlap M L N sym irr A B b ↔
    overlap M L N sym irr B A a.swap = overlap M L N sym irr B A b.swap := by
  constructor
  · exact swap_overlap M L N sym irr A B
  · intro h
    simpa using swap_overlap M L N sym irr B A h

theorem marker_region_left (a : SelectIndex M L A) {r : I → Bool}
    (h : marker M L A B a = .inl r) :
    ∃ x : Copy L, trim (A ∩ B) x.bits = r ∧
       overlap M L N sym irr A B (.inl a) =
         overlap M L N sym irr A B (.inl (cell M L A x)) := by
  rcases a with b|i|v
  · obtain ⟨y,hy⟩ := seenVec_exists b
    obtain ⟨x,hx⟩ := projectCopy_surjective M L (· ∈ A) y
    have H : Sum.inl b = cell M L A x := by
      apply congrArg Sum.inl
      exact Subtype.ext (hy.symm.trans (congrArg Copy.bits hx).symm)
    rw [H,marker_cell M L A B x] at h
    exact ⟨x,Sum.inl.inj h,congrArg (fun c => overlap M L N sym irr A B (.inl c)) H⟩
  · by_cases hi : i.val ∈ B
    · have h' := marker_residual_common M L A B i.val i.property hi
      change marker M L A B (.inr (.inl i)) = _ at h'
      rw [h'] at h
      contradiction
    · have h' := marker_residual_exclusive M L A B i.val i.property hi
      change marker M L A B (.inr (.inl i)) = _ at h'
      rw [h'] at h
      refine ⟨bridgeCopy L i false,?_,exclusive_aux_anchor M L N sym irr A B i i.property hi⟩
      rw [seamRegion_both L _ _ (fun h => hi (Finset.mem_inter.mp h).2)]
      exact Sum.inl.inj h
  · by_cases he : ∃ i ∈ B, Endpoint M i v.val
    · obtain ⟨i,hi,hx⟩ := he
      have ha : i ∉ A := fun ha => v.property ⟨i,ha⟩ hx
      have Hv (k) (hk : k ∈ A) : ¬ Endpoint M k v.val := v.property ⟨k,hk⟩
      have h' := marker_trio_exclusive M L A B v.val Hv i hi hx
      change marker M L A B (.inr (.inr v)) = _ at h'
      rw [h'] at h
      let x := defaultCopy L v.val
      refine ⟨x, (endpoint_trim_region M L sym _ i (fun h => ha (Finset.mem_inter.mp h).1) x hx).trans
        (Sum.inl.inj h),?_⟩
      obtain ⟨ht,E⟩ := exclusive_aux_trio_anchor M L N sym irr B A i hi ha x hx
      exact ((swap_overlap_iff M L N sym irr A B
        (a := .inl (.inr (.inr v))) (b := .inr (cell M L B x))).mpr E).trans
        (cell_anchor M L N sym irr A B x).symm
    · have Hv (k) (hk : k ∈ A) : ¬ Endpoint M k v.val := v.property ⟨k,hk⟩
      have Hb : ∀ i ∈ B, ¬ Endpoint M i v.val := fun j hj h => he ⟨j,hj,h⟩
      have h' := marker_trio_common M L A B v.val Hv Hb
      change marker M L A B (.inr (.inr v)) = _ at h'
      rw [h'] at h
      contradiction

theorem marker_region_either (a : ChosenPair M L A B) {r : I → Bool}
    (h : markerBoth M L A B a = .inl r) :
    ∃ x : Copy L, trim (A ∩ B) x.bits = r ∧
       overlap M L N sym irr A B a =
         overlap M L N sym irr A B (.inl (cell M L A x)) := by
  rcases a with a|b
  · exact marker_region_left M L N sym irr A B a h
  · obtain ⟨x,hx,he⟩ := marker_region_left M L N sym irr B A b h
    have hh := (swap_overlap_iff M L N sym irr A B
      (a := .inr b) (b := .inr (cell M L B x))).mpr he
    exact ⟨x,by simpa only [Finset.inter_comm A B] using hx,
      hh.trans (cell_anchor M L N sym irr A B x).symm⟩

theorem common_residual_overlap (i : I) (hA : i ∈ A) (hB : i ∈ B) :
    overlap M L N sym irr A B (.inl (residual M L A i hA)) =
    overlap M L N sym irr A B (.inr (residual M L B i hB)) := by
  have H := occ_link M L N sym irr A B (M.left i,3)
  rwa [residual_star M L N sym irr A _ i (.inl rfl) hA,
    residual_star M L N sym irr B _ i (.inl rfl) hB] at H

theorem common_trio_overlap (v : V)
    (hA : ∀ i ∈ A, ¬ Endpoint M i v) (hB : ∀ i ∈ B, ¬ Endpoint M i v) :
    overlap M L N sym irr A B (.inl (localTrio M L A v hA)) =
    overlap M L N sym irr A B (.inr (localTrio M L B v hB)) := by
  have H := occ_link M L N sym irr A B (v,(0:Fin 3).castSucc)
  rwa [trio_corner M L N sym irr A v hA, trio_corner M L N sym irr B v hB] at H

theorem marker_residual_iff (S T : Finset I) (a : SelectIndex M L S) (i : I) :
    marker M L S T a = .inr (.inl i) ↔
      ∃ (hS : i ∈ S), i ∈ T ∧ a = residual M L S i hS := by
  constructor
  · intro h
    rcases a with b|j|v
    · contradiction
    · by_cases hj : j.val ∈ T
      · have hh := marker_residual_common M L S T j.val j.property hj
        change marker M L S T (.inr (.inl j)) = _ at hh
        rw [hh] at h
        have E : j.val = i := Sum.inl.inj (Sum.inr.inj h)
        subst i
        exact ⟨j.property,hj,rfl⟩
      · have hh := marker_residual_exclusive M L S T j.val j.property hj
        change marker M L S T (.inr (.inl j)) = _ at hh
        rw [hh] at h
        contradiction
    · have hS (i) (hi : i ∈ S) : ¬ Endpoint M i v.val := v.property ⟨i,hi⟩
      by_cases he : ∃ i ∈ T, Endpoint M i v.val
      · obtain ⟨i,hi,hx⟩ := he
        have hh := marker_trio_exclusive M L S T v.val hS i hi hx
        change marker M L S T (.inr (.inr v)) = _ at hh
        rw [hh] at h
        contradiction
      · have hT (i) (hi : i ∈ T) : ¬ Endpoint M i v.val := fun H => he ⟨i,hi,H⟩
        have hh := marker_trio_common M L S T v.val hS hT
        change marker M L S T (.inr (.inr v)) = _ at hh
        rw [hh] at h
        exact (Sum.inr_ne_inl (Sum.inr.inj h)).elim
  · rintro ⟨hS,hT,rfl⟩
    exact marker_residual_common M L S T i hS hT

theorem marker_trio_iff (S T : Finset I) (a : SelectIndex M L S) (v : V) :
    marker M L S T a = .inr (.inr v) ↔
      ∃ (hS : ∀ i ∈ S, ¬ Endpoint M i v), (∀ i ∈ T, ¬ Endpoint M i v) ∧
        a = localTrio M L S v hS := by
  constructor
  · intro h
    rcases a with b|j|w
    · contradiction
    · by_cases hj : j.val ∈ T
      · have hh := marker_residual_common M L S T j.val j.property hj
        change marker M L S T (.inr (.inl j)) = _ at hh
        rw [hh] at h
        exact (Sum.inl_ne_inr (Sum.inr.inj h)).elim
      · have hh := marker_residual_exclusive M L S T j.val j.property hj
        change marker M L S T (.inr (.inl j)) = _ at hh
        rw [hh] at h
        contradiction
    · have hS (i) (hi : i ∈ S) : ¬ Endpoint M i w.val := w.property ⟨i,hi⟩
      by_cases he : ∃ i ∈ T, Endpoint M i w.val
      · obtain ⟨i,hi,hx⟩ := he
        have hh := marker_trio_exclusive M L S T w.val hS i hi hx
        change marker M L S T (.inr (.inr w)) = _ at hh
        rw [hh] at h
        contradiction
      · have hT (i) (hi : i ∈ T) : ¬ Endpoint M i w.val := fun H => he ⟨i,hi,H⟩
        have hh := marker_trio_common M L S T w.val hS hT
        change marker M L S T (.inr (.inr w)) = _ at hh
        rw [hh] at h
        have E : w.val = v := Sum.inr.inj (Sum.inr.inj h)
        subst v
        exact ⟨hS,hT,rfl⟩
  · rintro ⟨hS,hT,rfl⟩
    exact marker_trio_common M L S T v hS hT

/-- Exact overlap components. Regional markers distinguish the actual
connected regions; isolated common residuals and trios carry separate
markers and contribute zero to the closed-piece distance. -/
theorem overlap_iff_marker {O : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L O) x y)
    (a b : ChosenPair M L A B) :
    overlap M L N sym irr A B a = overlap M L N sym irr A B b ↔
      markerBoth M L A B a = markerBoth M L A B b := by
  constructor
  · exact marker_of_equal_overlap M L N sym irr A B
  · intro H
    cases hm : markerBoth M L A B a with
    | inl r =>
      have hn := H.symm.trans hm
      obtain ⟨x,hx,Hx⟩ := marker_region_either M L N sym irr A B a hm
      obtain ⟨y,hy,Hy⟩ := marker_region_either M L N sym irr A B b hn
      exact Hx.trans ((overlap_same_region M L N sym irr A B hconn (hx.trans hy.symm)).trans
        ((cell_anchor M L N sym irr A B y).symm.trans Hy.symm))
    | inr isolated =>
      have hn := H.symm.trans hm
      cases isolated with
      | inl i =>
        rcases a with a|a <;> rcases b with b|b
        · obtain ⟨_,_,rfl⟩ := (marker_residual_iff M L A B a i).mp hm
          obtain ⟨_,_,rfl⟩ := (marker_residual_iff M L A B b i).mp hn
          rfl
        · obtain ⟨hA,hB,rfl⟩ := (marker_residual_iff M L A B a i).mp hm
          obtain ⟨_,_,rfl⟩ := (marker_residual_iff M L B A b i).mp hn
          exact common_residual_overlap M L N sym irr A B i hA hB
        · obtain ⟨hB,hA,rfl⟩ := (marker_residual_iff M L B A a i).mp hm
          obtain ⟨_,_,rfl⟩ := (marker_residual_iff M L A B b i).mp hn
          exact (common_residual_overlap M L N sym irr A B i hA hB).symm
        · obtain ⟨_,_,rfl⟩ := (marker_residual_iff M L B A a i).mp hm
          obtain ⟨_,_,rfl⟩ := (marker_residual_iff M L B A b i).mp hn
          rfl
      | inr v =>
        rcases a with a|a <;> rcases b with b|b
        · obtain ⟨_,_,rfl⟩ := (marker_trio_iff M L A B a v).mp hm
          obtain ⟨_,_,rfl⟩ := (marker_trio_iff M L A B b v).mp hn
          rfl
        · obtain ⟨hA,hB,rfl⟩ := (marker_trio_iff M L A B a v).mp hm
          obtain ⟨_,_,rfl⟩ := (marker_trio_iff M L B A b v).mp hn
          exact common_trio_overlap M L N sym irr A B v hA hB
        · obtain ⟨hB,hA,rfl⟩ := (marker_trio_iff M L B A a v).mp hm
          obtain ⟨_,_,rfl⟩ := (marker_trio_iff M L A B b v).mp hn
          exact (common_trio_overlap M L N sym irr A B v hA hB).symm
        · obtain ⟨_,_,rfl⟩ := (marker_trio_iff M L B A a v).mp hm
          obtain ⟨_,_,rfl⟩ := (marker_trio_iff M L B A b v).mp hn
          rfl

#print axioms overlap_iff_marker
end
end TIR2.V88.Separators
