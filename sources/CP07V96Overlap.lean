import CP07V96GlobalSpectrum

open scoped BigOperators
open Finset

namespace TIR2.CP07.V96
noncomputable section
open Classical
set_option linter.unusedSectionVars false

variable {V E L R : Type*} [Fintype V] [Fintype E] [Fintype L] [Fintype R]

def indicator {A : Type*} (H : Finset A) (a : A) : Bit := if a ∈ H then 1 else 0

def selected {A : Type*} [Fintype A] (p : A → Bit) : Finset A := univ.filter (p · = 1)

lemma bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  have h := ZMod.val_lt x
  have h₂ : x.val = 0 ∨ x.val = 1 := by omega
  rcases h₂ with hh | hh
  · exact Or.inl ((ZMod.val_eq_zero x).mp hh)
  · exact Or.inr (by rw [← ZMod.natCast_zmod_val x, hh]; rfl)

theorem indicator_selected {A : Type*} [Fintype A] (p : A → Bit) :
    indicator (selected p) = p := by
  ext a
  rcases bit_cases (p a) with h|h <;> simp [indicator,selected,h]

theorem componentSum_indicator (l r : E → V) (Q : Finset V) (c : Components l r) :
    componentSum l r (indicator Q) c = ((Q.filter (component l r · = c)).card : Bit) := by
  change (∑ v, if component l r v = c then indicator Q v else 0) = _
  rw [← Finset.sum_filter, card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, indicator]
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp [and_comm]

/-- Every selection of component-even vertex parities is realized by a
literal subset of the labelled edges (allowing parallel edges). -/
theorem incidence_indicator_iff (l r : E → V) (Q : Finset V) :
    (∃ H : Finset E, incidence l r (indicator H) = indicator Q) ↔
      ∀ c : Components l r, (Q.filter (component l r · = c)).card % 2 = 0 := by
  constructor
  · rintro ⟨H,h⟩ c
    have hh : indicator Q ∈ LinearMap.range (incidence l r) := ⟨indicator H,h⟩
    rw [incidence_range_eq_ker, LinearMap.mem_ker] at hh
    have h' := congrFun hh c
    rw [componentSum_indicator] at h'
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp h')
  · intro h
    have hQ : indicator Q ∈ LinearMap.ker (componentSum l r) := by
      rw [LinearMap.mem_ker]
      ext c
      rw [componentSum_indicator]
      exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mpr (Nat.dvd_iff_mod_eq_zero.mpr (h c))
    rw [← incidence_range_eq_ker] at hQ
    obtain ⟨x,hx⟩ := hQ
    exact ⟨selected x,by simpa only [indicator_selected] using hx⟩

/-- Edges are indexed by occurrences, with separate left and right piece
types so that repeated intersections remain distinct edges. -/
def leftEndpoint (p : E → L) : E → L ⊕ R := Sum.inl ∘ p

def rightEndpoint (p : E → R) : E → L ⊕ R := Sum.inr ∘ p

theorem overlap_left (p : E → L) (q : E → R) (H : Finset E) (i : L) :
    incidence (leftEndpoint (R:=R) p) (rightEndpoint q) (indicator H) (.inl i) =
      ((H.filter (p · = i)).card : Bit) := by
  change (∑ e, indicator H e • edgeVec (leftEndpoint p) (rightEndpoint q) e) (.inl i) = _
  rw [sum_apply]
  simp only [edgeVec_eq, Pi.smul_apply, smul_eq_mul, Pi.add_apply, vertexVec,
    leftEndpoint, rightEndpoint, Function.comp_apply, Sum.inl.injEq, reduceCtorEq, if_false, add_zero,
    mul_ite, mul_one, mul_zero]
  rw [← sum_filter, card_eq_sum_ones, Nat.cast_sum]
  simp only [indicator,Nat.cast_one]
  rw [← sum_filter]
  congr 1
  ext e
  simp [and_comm]

theorem overlap_right (p : E → L) (q : E → R) (H : Finset E) (i : R) :
    incidence (leftEndpoint p) (rightEndpoint (L:=L) q) (indicator H) (.inr i) =
      ((H.filter (q · = i)).card : Bit) := by
  change (∑ e, indicator H e • edgeVec (leftEndpoint p) (rightEndpoint q) e) (.inr i) = _
  rw [sum_apply]
  simp only [edgeVec_eq, Pi.smul_apply, smul_eq_mul, Pi.add_apply, vertexVec,
    leftEndpoint, rightEndpoint, Function.comp_apply, Sum.inr.injEq, reduceCtorEq, if_false, zero_add,
    mul_ite, mul_one, mul_zero]
  rw [← sum_filter, card_eq_sum_ones, Nat.cast_sum]
  simp only [indicator,Nat.cast_one]
  rw [← sum_filter]
  congr 1
  ext e
  simp [and_comm]

theorem overlap_parities_iff (p : E → L) (q : E → R) (Q : Finset (L ⊕ R)) :
    (∃ H : Finset E,
      (∀ i : L, ((H.filter (p · = i)).card : Bit) = indicator Q (.inl i)) ∧
      (∀ j : R, ((H.filter (q · = j)).card : Bit) = indicator Q (.inr j))) ↔
    ∀ c : Components (leftEndpoint p) (rightEndpoint q),
      (Q.filter (component (leftEndpoint p) (rightEndpoint q) · = c)).card % 2 = 0 := by
  rw [← incidence_indicator_iff]
  constructor
  · rintro ⟨H,hL,hR⟩
    refine ⟨H,funext (fun z => ?_)⟩
    cases z with
    | inl i => rw [overlap_left,hL]
    | inr j => rw [overlap_right,hR]
  · rintro ⟨H,h⟩
    refine ⟨H,fun i => ?_,fun j => ?_⟩
    · rw [← overlap_left (q:=q), h]
    · rw [← overlap_right (p:=p), h]

/-- Two distinguished pieces differ precisely when a component
containing a passage contains at least one closed piece. -/
theorem active_overlap_iff (p : E → L) (q : E → R) (u : L) (v : R) :
    (∃ z : L ⊕ R, z ≠ .inl u ∧ z ≠ .inr v ∧
      (component (leftEndpoint p) (rightEndpoint q) z =
          component (leftEndpoint p) (rightEndpoint q) (.inl u) ∨
       component (leftEndpoint p) (rightEndpoint q) z =
          component (leftEndpoint p) (rightEndpoint q) (.inr v))) ↔
    ¬ ∀ e, p e = u ↔ q e = v := by
  let l := leftEndpoint (R:=R) p
  let r := rightEndpoint (L:=L) q
  let pass : L ⊕ R → Prop := fun z => z = .inl u ∨ z = .inr v
  constructor
  · rintro ⟨z,hzu,hzv,hr⟩ h
    have same : ∀ a b, Relation.EqvGen (Step l r) a b → (pass a ↔ pass b) := by
      intro a b hh
      induction hh with
      | rel a b hh =>
        obtain ⟨e,rfl,rfl⟩ := hh
        simpa [pass,l,r,leftEndpoint,rightEndpoint] using h e
      | refl a => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hp : pass z := by
      rcases hr with hr|hr
      · exact (same _ _ (Quotient.exact hr)).mpr (Or.inl rfl)
      · exact (same _ _ (Quotient.exact hr)).mpr (Or.inr rfl)
    exact hp.elim hzu hzv
  · intro hh
    push_neg at hh
    obtain ⟨e,he⟩ := hh
    have ee := component_edge l r e
    rcases he with ⟨h,h'⟩ | ⟨h,h'⟩
    · have h₂ : l e = .inl u := congrArg Sum.inl h
      exact ⟨.inr (q e),by simp,by simp [h'],Or.inl (ee.symm.trans (congrArg (component l r) h₂))⟩
    · have h₂ : r e = .inr v := congrArg Sum.inr h'
      exact ⟨.inl (p e),by simp [h],by simp,Or.inr (ee.trans (congrArg (component l r) h₂))⟩


end
end TIR2.CP07.V96
