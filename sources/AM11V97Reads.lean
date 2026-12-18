import AM11V97Spectrum

namespace TIR2.AM11.V97
open TIR2.V88.Separators TIR2.V57.Geometry TIR2.Amigo05.V70
open TIR2.CP07.V96
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} (L : SideLabels M)
variable (N : Numbering (adj := adj))

local instance : Fintype (Retained M) := Fintype.ofFinite _

def leftMask : Option (Marked M) → V → Mask
  | none => fun _ => starMask
  | some v => TMask v.val

theorem retained_left_membership (p : Retained M) (a : Option (Marked M)) :
    p.val ∈ points (leftMask a) ↔ leftOwner p = a := by
  classical
  rcases p with ⟨⟨v,j⟩,hp⟩
  change j.val = 3 ∨ ∃ i, Endpoint M i v at hp
  cases a with
  | none =>
    rw [points_iff]
    change hasPoint starMask j = true ↔ _
    rw [hasPoint_star]
    by_cases h : j.val = 3 <;> simp [leftOwner,h]
  | some w =>
    rw [points_iff]
    change hasPoint (TMask w.val v) j = true ↔ _
    by_cases hj : j.val = 3
    · by_cases hv : v = w.val <;> simp [TMask,hv,hj,leftOwner]
    · have hp' := hp.resolve_left hj
      by_cases hv : v = w.val
      · have hV : (⟨v,hp'⟩ : Marked M) = w := Subtype.ext hv
        simp [TMask,hv,hj,leftOwner,hV]
      · simp [TMask,hv,hj,leftOwner,Subtype.ext_iff]

theorem retained_right_membership (sym : Symmetric adj) (irr : Irreflexive adj)
    (p : Retained M) (b : Right L) :
    p.val ∈ points (allColumn N sym (rightIndex L b)) ↔ rightOwner L N sym irr p = b := by
  simpa only [points_iff] using (rightOwner_iff L N sym irr p b).symm

theorem canonical_retained (a : Option (Marked M)) (p : V × Fin 4)
    (h : p ∈ points (leftMask a)) : p.2.val = 3 ∨ ∃ i, Endpoint M i p.1 := by
  rw [points_iff] at h
  rcases p with ⟨v,j⟩
  cases a with
  | none =>
    exact .inl ((hasPoint_star _).mp h)
  | some w =>
    change hasPoint (TMask w.val v) j = true at h
    by_cases hv : v = w.val
    · exact .inr (hv.symm ▸ w.property)
    · simp [TMask,hv] at h

theorem retained_right_subset (sym : Symmetric adj) (irr : Irreflexive adj)
    (b : Right L) (p : V × Fin 4) (h : p ∈ points (allColumn N sym (rightIndex L b))) :
    p.2.val = 3 ∨ ∃ i, Endpoint M i p.1 := by
  by_contra! hret
  rcases p with ⟨v,j⟩
  change j.val ≠ 3 ∧ ∀ i, ¬ Endpoint M i v at hret
  let c : AllIndex L := .inr (.inr ⟨v,hret.2⟩)
  have hc : hasPoint (allColumn N sym c v) j = true := by
    change hasPoint (TMask v v) j = true
    simp [TMask,hret.1]
  obtain ⟨d,hd,hu⟩ := allColumn_cover (L := L) N sym irr v j
  have H := (hu c hc).trans (hu (rightIndex L b) ((points_iff _ _).mp h)).symm
  cases b <;> simp [c,rightIndex] at H

/-- Auxiliary incidence identity for a selected subset of occurrences. -/
theorem incidence_selected (sym : Symmetric adj) (irr : Irreflexive adj)
    (H : Finset (V × Fin 4)) (a : Option (Marked M)) (b : Right L) :
    let h : Retained M → Bit := fun p => if p.val ∈ H then 1 else 0
    incidence (lft L) (rgt L N sym irr) h (.inl a) =
      ((H ∩ points (leftMask a)).card : Bit) ∧
    incidence (lft L) (rgt L N sym irr) h (.inr b) =
      ((H ∩ points (allColumn N sym (rightIndex L b))).card : Bit) := by
  classical
  let f : Retained M ↪ V × Fin 4 := ⟨Subtype.val,Subtype.val_injective⟩
  have eqcount (S : Finset (V × Fin 4))
      (hs : ∀ p ∈ S, p.2.val = 3 ∨ ∃ i, Endpoint M i p.1) :
      (Finset.univ.filter (fun p : Retained M => p.val ∈ H ∧ p.val ∈ S)).map f = H ∩ S := by
    ext p
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
    constructor
    · rintro ⟨x,h,rfl⟩; exact h
    · intro h
      exact ⟨⟨p,hs p h.2⟩,h,rfl⟩
  have goal (S : Finset (V × Fin 4)) (hs : ∀ p ∈ S, p.2.val = 3 ∨ ∃ i, Endpoint M i p.1) :
      (∑ p : Retained M, (if p.val ∈ H then (1:Bit) else 0) *
        (if p.val ∈ S then 1 else 0)) = ((H ∩ S).card : Bit) := by
    have e (p : Retained M) : (if p.val ∈ H then (1:Bit) else 0) *
        (if p.val ∈ S then 1 else 0) = if p.val ∈ H ∧ p.val ∈ S then 1 else 0 := by
      by_cases h : p.val ∈ H <;> by_cases q : p.val ∈ S <;> simp [h,q]
    simp_rw [e]
    rw [Finset.sum_boole,← eqcount _ hs,Finset.card_map]
  constructor
  · change ((∑ p : Retained M, _ • edgeVec (lft L) (rgt L N sym irr) p) : Nodes L → Bit) (.inl a) = _
    rw [Finset.sum_apply]
    have hcall := retained_left_membership (M := M)
    simp only [Pi.smul_apply,edgeVec,Pi.add_apply,lft,rgt,Sum.inl.injEq,Sum.inr_ne_inl,
      if_false,add_zero,smul_eq_mul,← hcall]
    exact goal _ (fun p hp => canonical_retained a p hp)
  · change ((∑ p : Retained M, _ • edgeVec (lft L) (rgt L N sym irr) p) : Nodes L → Bit) (.inr b) = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,edgeVec,Pi.add_apply,lft,rgt,Sum.inr.injEq,Sum.inl_ne_inr,
      if_false,zero_add,smul_eq_mul,← retained_right_membership L N sym irr]
    exact goal _ (fun p hp => retained_right_subset L N sym irr b p hp)

#print axioms incidence_selected
end
end TIR2.AM11.V97
