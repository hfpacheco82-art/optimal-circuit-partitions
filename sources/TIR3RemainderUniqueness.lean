import TIR3NonunitaryMasks

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR3.NonunitaryMasks TIR3.DoubleCharge

namespace TIR3.RemainderUniqueness
variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

def Unit (c : Finset (V × Fin 4)) : Prop := ∀ v, (atVertex c v).card ≤ 1

/-- After the unitary weights are fixed, exact occurrence coverage determines
every remaining weight. A residual has a private star among these columns;
a trio has a corner not used by the only possible residual at its vertex. -/
theorem unique (C : I → Finset (V × Fin 4)) (inj : Function.Injective C)
    (w z : I → ℝ)
    (same : ∀ p : V × Fin 4, (∑ i, w i * (if p ∈ C i then 1 else 0)) =
      ∑ i, z i * (if p ∈ C i then 1 else 0))
    (support : ∀ i, w i ≠ z i →
      (∃ a, C i = residual M L a) ∨ ∃ v, C i = toPointSet (singleTrio v)) :
    w = z := by
  classical
  have isolate (i : I) (p : V × Fin 4) (hp : p ∈ C i)
      (priv : ∀ j, p ∈ C j → w j ≠ z j → j = i) : w i = z i := by
    have H (j : I) (hj : j ∈ (Finset.univ : Finset I)) :
        (w j - z j) * (if p ∈ C j then 1 else 0) = if j = i then w i - z i else 0 := by
      by_cases ji : j = i
      · subst j; simp [hp]
      · by_cases hj : p ∈ C j
        · have e : w j = z j := Classical.byContradiction (fun h => ji (priv j hj h))
          simp [e,ji]
        · simp [hj,ji]
    have zero := same p
    have hzero : (∑ j, (w j - z j) * (if p ∈ C j then 1 else 0)) = 0 := by
      simp only [sub_mul,Finset.sum_sub_distrib,zero,sub_self]
    rw [Finset.sum_congr rfl H] at hzero
    exact sub_eq_zero.mp (by simpa using hzero)
  have res_eq (i : I) (a : J) (e : C i = residual M L a) : w i = z i := by
    apply isolate i (M.left a,3)
    · rw [e,TIR3.NonunitaryMasks.residual_star]; exact .inl rfl
    · intro j hj ne
      rcases support j ne with ⟨b,hb⟩|⟨v,hv⟩
      · have ep := (TIR3.NonunitaryMasks.residual_star M L b _).mp (hb ▸ hj)
        have eq := M.disjoint b a (M.left a) ep (.inl rfl)
        exact inj (hb.trans (eq.symm ▸ e.symm))
      · exact ((trio_points v (M.left a) 3).mp (hv ▸ hj)).2 rfl |>.elim
  have protect (v : V) : ∃ k : Fin 4, k ≠ 3 ∧ ∀ a, (v,k) ∉ residual M L a := by
    by_cases h : ∃ a, Endpoint M a v
    · obtain ⟨a,ha⟩ := h
      let j := spliceIdx (fromLabelling L) (netSym (G := G)) a v ha
      obtain ⟨k,hk⟩ : ∃ k : Fin 3, k ≠ j :=
        (by decide : ∀ j : Fin 3, ∃ k : Fin 3, k ≠ j) j
      refine ⟨k.castSucc,(by decide : ∀ j : Fin 3, j.castSucc ≠ (3 : Fin 4)) k,?_⟩
      intro b hb
      obtain ⟨ep,g|g⟩ := (residual_mem M L b v _).mp hb
      · exact (by decide : ∀ j : Fin 3, j.castSucc ≠ (3 : Fin 4)) k g
      · have H := M.disjoint b a v ep ha
        subst b
        exact hk (Fin.ext (congrArg (fun x : Fin 4 => x.val) g))
    · exact ⟨0,by decide,fun a ha => h ⟨a,((residual_mem M L a v 0).mp ha).1⟩⟩
  funext i
  apply Classical.byContradiction
  intro hi
  apply hi
  rcases support i hi with ⟨a,ha⟩|⟨v,hv⟩
  · exact res_eq i a ha
  · obtain ⟨k,hk,hfree⟩ := protect v
    apply isolate i (v,k)
    · rw [hv,trio_points]; exact ⟨rfl,hk⟩
    · intro j hj ne
      rcases support j ne with ⟨a,ha⟩|⟨u,hu⟩
      · exact (hfree a (ha ▸ hj)).elim
      · have vu := ((trio_points u v k).mp (hu ▸ hj)).1
        exact inj (hu.trans (vu ▸ hv.symm))

end TIR3.RemainderUniqueness

#print axioms TIR3.RemainderUniqueness.unique
