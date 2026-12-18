import M08V88BuildRead

open scoped BigOperators
namespace TIR2.V88.Separators

open TIR2.V57.Geometry TIR2.Amigo05.V70
variable {V I : Type*}
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} {L : SideLabels M}
variable (N : Numbering (adj := adj))

section Finite
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem allColumn_coherent_closed (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (c : AllIndex L) : OpenCoh N (fun _ _ => True) (allColumn N sym c) := by
  rcases c with b|i|t
  · exact piece_coh N _ b.val
  · exact DMask_coherent N sym irrefl i _
  · intro v w j k hv hw _
    simp [allColumn]

theorem occurrence_count (sym : Symmetric adj) (irrefl : Irreflexive adj) (v : V) (j : Fin 4) :
    (∑ c : AllIndex L, (hasPoint (allColumn N sym c v) j).toNat) = 1 := by
  classical
  obtain ⟨c,hc,hu⟩ := allColumn_cover (L := L) N sym irrefl v j
  have he (p : AllIndex L) :
      (hasPoint (allColumn N sym p v) j).toNat = if p = c then 1 else 0 := by
    by_cases h : p = c
    · subst p
      simp [hc]
    · have hnot : hasPoint (allColumn N sym p v) j = false :=
        Bool.eq_false_iff.mpr (fun hh => h (hu p hh))
      simp [h,hnot]
  simp [he,Finset.sum_ite_eq']

theorem selector_count_lower (sym : Symmetric adj) (irrefl : Irreflexive adj) (v : V) (j : Fin 3) :
    1 ≤ ∑ c : AllIndex L, (flagAt (allColumn N sym c v) j).toNat := by
  classical
  have he : (∑ c : AllIndex L, (flagAt (allColumn N sym c v) j).toNat) =
      (Finset.univ.filter (fun c : AllIndex L => flagAt (allColumn N sym c v) j)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro c _
    cases flagAt (allColumn N sym c v) j <;> decide
  rw [he]
  by_cases h : ∃ i, Ends (M := M) v (N.nbr v j) i
  · obtain ⟨i,hi⟩ := h
    rw [read_count_when_selected N sym irrefl v j i hi]
    decide
  · push_neg at h
    rw [read_count_when_unselected N sym irrefl v j h]


/-- The opening leaves one passage 11 and all other columns 00. -/
theorem unique_opened_part (sym : Symmetric adj) (irrefl : Irreflexive adj) {s t : V} (j k : Fin 3)
    (hs : N.nbr s j = t) (ht : N.nbr t k = s)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) :
    ∃ opened : AllIndex L,
      (∀ c, flagAt (allColumn N sym c s) j = true ↔ c = opened) ∧
      (∀ c, flagAt (allColumn N sym c t) k = true ↔ c = opened) := by
  obtain ⟨opened,h₀,hu⟩ := unselected_read N sym irrefl s j (by rw [hs]; exact hopen)
  have he (c : AllIndex L) :
      flagAt (allColumn N sym c s) j = true ↔ c = opened :=
    ⟨hu c,fun eq => eq.symm ▸ h₀⟩
  refine ⟨opened,he,fun c => ?_⟩
  rw [← allColumn_coherent_closed N sym irrefl c s t j k hs ht trivial]
  exact he c
end Finite
#print axioms unique_opened_part
#print axioms occurrence_count
#print axioms selector_count_lower
end TIR2.V88.Separators
