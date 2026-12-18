import M05V72Separators
import M06BridgeBudget

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core

namespace M07.V78
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

/-- Both sides of a putative cut of size at most two are dense enough to
contain cores. A small positive perturbation lets us reuse the strict
pruning theorem even when the given budget has zero coordinates. -/
theorem cut3_of_budget (r : V → ℝ) (hr : ∀ v, 0 ≤ r v)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (S : Finset V) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    3 ≤ (cut G S).card := by
  classical
  by_contra! h
  have hc : Sᶜ.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    exact fun h => hproper (Finset.Subset.antisymm (Finset.subset_univ _) h)
  let ε : ℝ := 1 / (6 * Fintype.card V)
  have hn : 0 < Fintype.card V := (Fintype.card_pos_iff.mpr ⟨hne.choose⟩)
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have he : 0 < ε := by dsimp [ε]; positivity
  let r' : V → ℝ := fun v => r v + ε
  have hp (v : V) : 0 < r' v := by dsimp [r']; linarith [hr v]
  have budget' (U : Finset V) (hU : eligible G U) : 6 ≤ cost G r' U := by
    have H := Finset.sum_le_sum (s := U) (fun v _ => show r v ≤ r' v by dsimp [r']; linarith)
    have H' := budget U hU
    unfold cost at *
    linarith
  have hsum : ∑ v, r' v = 1 + 1/6 := by
    simp only [r', Finset.sum_add_distrib, total, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    dsimp [ε]
    rw [add_right_inj]
    field_simp <;> ring
  have oneSide (A : Finset V) (ha : A.Nonempty) (hs : (cut G A).card < 3) :
      6 ≤ cost G r' A := by
    have hh := local_double_count G A
    have hpos := Finset.card_pos.mpr ha
    have hsmall := M04.Geometry.inside_bound G A
    have htwo : 2 ≤ A.card := by
      by_contra! hh2
      have ha1 : A.card = 1 := by omega
      rw [ha1] at hsmall hh
      have hzero : Nat.choose 1 2 = 0 := by decide
      rw [hzero] at hsmall
      omega
    have hd : A.card ≤ (inside G A).card := by omega
    obtain ⟨U,_,hu,_,heq|hlt⟩ :=
      connected_core_or_whole G r' hp A ha hd
    · exact heq ▸ budget' U hu
    · exact (budget' U hu).trans hlt.le
  have ha := oneSide S hne h
  have hb := oneSide Sᶜ hc (by rwa [cut_compl G])
  have hs := Finset.sum_add_sum_compl S r'
  rw [hsum] at hs
  unfold cost at ha hb
  rw [cut_compl G] at hb
  have hh : (↑(cut G S).card : ℝ) ≤ 2 := by exact_mod_cast (show (cut G S).card ≤ 2 by omega)
  linarith

theorem rational_cut3 (q : V → ℚ) (hr : ∀ v, 0 ≤ q v)
    (total : ∑ v,q v = 1) (budget : TIR2.Amigo05.V70.geomBudget G q)
    (S : Finset V) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    3 ≤ (cut G S).card := by
  apply cut3_of_budget G (fun v => (q v : ℝ)) _ _ (M06.Bridge.real_geom_budget q budget) S hne hproper
  · intro v
    change (0 : ℝ) ≤ (q v : ℝ)
    exact_mod_cast hr v
  · change (∑ v, (q v : ℝ)) = 1
    exact_mod_cast total

/-- After cut3 is derived, only the admissibility rows of cuts of size 3–5
can be nontrivial. The rows are still tied to their actual supports. -/
theorem budget_iff_short_cyclic_sides (r : V → ℝ) (hr : ∀ v, 0 ≤ r v)
    (total : ∑ v,r v = 1)
    (cut3 : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ (cut G S).card) :
    (∀ S, eligible G S → 6 ≤ cost G r S) ↔
    (∀ S, eligible G S → 3 ≤ (cut G S).card → (cut G S).card ≤ 5 → 6 ≤ cost G r S) := by
  constructor
  · exact fun h S hs _ _ => h S hs
  · intro h S hs
    by_cases hS : S = Finset.univ
    · subst S
      unfold cost
      rw [total]
      linarith [Nat.cast_nonneg (α := ℝ) (cut G (Finset.univ : Finset V)).card]
    · by_cases ht : (cut G S).card ≤ 5
      · exact h S hs (cut3 S hs.1 hS) ht
      · have hh : (6:ℝ) ≤ (cut G S).card := by exact_mod_cast (show 6 ≤ (cut G S).card by omega)
        have hnn : 0 ≤ ∑ v ∈ S, r v := Finset.sum_nonneg (fun v _ => hr v)
        unfold cost
        linarith

end M07.V78
#print axioms M07.V78.cut3_of_budget
#print axioms M07.V78.rational_cut3
#print axioms M07.V78.budget_iff_short_cyclic_sides
