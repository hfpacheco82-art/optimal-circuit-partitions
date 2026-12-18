import M05V71Bounds
import Mathlib.Algebra.Order.Field.Basic

noncomputable section
open scoped BigOperators
namespace M05.V71

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]

variable (vert : Half E → V)

theorem prescribedInternalMass (S : I → Finset V) (u : I → ℝ) (k : ℝ)
    (cover : ∀ v, covering S u v = k)
    (crossingUnit : ∀ e, crossing S u (vert (e,false)) (vert (e,true)) = 1) :
    ∀ e, internalMass S u (vert (e,false)) (vert (e,true)) = k-1 := by
  intro e
  have h := cover_split S u (vert (e,false)) (vert (e,true))
  rw [cover,crossingUnit] at h
  linarith

theorem k_three_no_extra_odd_rows (S : I → Finset V) (u : I → ℝ)
    (hu : ∀ j, 0 ≤ u j)
    (cover : ∀ v, covering S u v = 3)
    (crossingUnit : ∀ e, crossing S u (vert (e,false)) (vert (e,true)) = 1) :
    ConditionP vert S u 3 := by
  apply (conditionP_short_test vert S u 3 hu (prescribedInternalMass vert S u 3 cover crossingUnit)).2
  intro A _ hcard hlt
  have hh : (3:ℝ) ≤ ((bitSet A).card : ℝ) := by exact_mod_cast hcard
  linarith

/-- An explicit nonzero δ with all odd rows certified, in contrast with a
    balanced-cover-only relaxation. This characterizes the normalized
    noncanonical face candidates; it does not assert such balances exist. -/
theorem nonzeroFaceCandidate_iff (S : I → Finset V) (u : I → ℝ) (k : ℝ)
    (hk : 0 ≤ k) (hu : ∀ j, 0 ≤ u j)
    (cover : ∀ v, covering S u v = k)
    (crossingUnit : ∀ e, crossing S u (vert (e,false)) (vert (e,true)) = 1) :
    (∃ δ > 0, δ ≤ 1/4 ∧ 0 ≤ 1-δ*k ∧
      ∀ L A, (∑ e, A e) = 1 → 1 ≤ scaledRow vert S u k δ L A) ↔
      ConditionP vert S u k := by
  constructor
  · rintro ⟨δ,hd,_,_,feas⟩
    exact conditionP_necessary vert S u k δ hd feas
  · intro pp
    let δ : ℝ := 1/(4+4*k)
    have hden : 0 < (4:ℝ)+4*k := by linarith
    have hd : 0 < δ := by exact one_div_pos.mpr hden
    have he : δ*(4+4*k) = 1 := div_mul_cancel₀ _ (ne_of_gt hden)
    have hu' := mul_nonneg hd.le hk
    have hδ : δ ≤ 1/4 := by nlinarith
    have ht : 0 ≤ 1-δ*k := by nlinarith
    exact ⟨δ,hd,hδ,ht,
      conditionP_sufficient vert S u k δ hd.le hδ ht hu cover
        (prescribedInternalMass vert S u k cover crossingUnit) pp⟩

end M05.V71
