import CP07V96Incidence
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset Submodule

namespace TIR2.CP07.V96
noncomputable section
open Classical
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

universe u v
variable {K : Type u} {S : Type v} [Fintype K] [Fintype S]

abbrev Marginal (K : Type*) := K → ℝ
abbrev Interaction (S : Type*) := S → ℝ
abbrev Row (K S : Type*) := Marginal K × Interaction S

def target (s : S) : Row K S := (0, Pi.single s 1)

/-- Query alphabet after projection onto the target interaction coordinates.
Extra interaction coordinates project to zero. d is restricted only for a
row exposing a target; singletons and unused queries may have arbitrary
marginal part for the lower bound. -/
def Allowed (A : S → Marginal K → Prop) (q : Row K S) : Prop :=
  q.2 = 0 ∨ ∃ s, A s q.1 ∧ (q.2 = Pi.single s 1 ∨ q.2 = Pi.single s (-1))

def Lift (A : S → Marginal K → Prop) (d : S → Marginal K) : Prop := ∀ s, A s (d s)

def rowRank {J : Type*} (d : J → Marginal K) : ℕ :=
  Module.finrank ℝ (span ℝ (Set.range d))

def minRank (A : S → Marginal K → Prop) : ℕ :=
  sInf {r | ∃ d, Lift A d ∧ rowRank d = r}

theorem minRank_attained (A : S → Marginal K → Prop) (h : ∃ d, Lift A d) :
    ∃ d, Lift A d ∧ rowRank d = minRank A := by
  obtain ⟨d,hd⟩ := h
  have hn : ({r | ∃ d, Lift A d ∧ rowRank d = r} : Set ℕ).Nonempty := ⟨rowRank d,d,hd,rfl⟩
  exact Nat.sInf_mem hn

theorem minRank_le (A : S → Marginal K → Prop) {d} (hd : Lift A d) :
    minRank A ≤ rowRank d :=
  Nat.sInf_le (show rowRank d ∈ {r | ∃ f, Lift A f ∧ rowRank f = r} from ⟨d,hd,rfl⟩)

theorem targets_independent : LinearIndependent ℝ (target (K:=K) (S:=S)) := by
  have H := (Pi.basisFun ℝ S).linearIndependent
  apply LinearIndependent.of_comp (LinearMap.snd ℝ (Marginal K) (Interaction S))
  simpa [target, Function.comp_def, Pi.basisFun_apply] using H

theorem target_has_query {J : Type*} (q : J → Row K S) (s : S)
    (ht : target (K:=K) s ∈ span ℝ (Set.range q)) :
    ∃ j, (q j).2 s ≠ 0 := by
  by_contra! h
  let f : Row K S →ₗ[ℝ] ℝ := (LinearMap.proj s).comp (LinearMap.snd ℝ (Marginal K) (Interaction S))
  have hs : span ℝ (Set.range q) ≤ LinearMap.ker f := span_le.mpr (by
    rintro _ ⟨j,rfl⟩
    exact h j)
  have he := LinearMap.mem_ker.mp (hs ht)
  simpa [f,target] using he

theorem lower_query_bound {J : Type*} [Fintype J] (A : S → Marginal K → Prop)
    (q : J → Row K S) (hq : ∀ j, Allowed A (q j))
    (ht : ∀ s, target (K:=K) s ∈ span ℝ (Set.range q)) :
    (∃ d, Lift A d) ∧ Fintype.card S + minRank A ≤ Fintype.card J := by
  have H (s : S) : ∃ j, (q j).2 s ≠ 0 := target_has_query q s (ht s)
  let pick (s : S) := (H s).choose
  let d (s : S) := (q (pick s)).1
  have hd : Lift A d := by
    intro s
    have ne := (H s).choose_spec
    rcases hq (pick s) with hz | ⟨t,hat,hpt⟩
    · simp [pick,hz] at ne
    · have hst : t = s := by
        by_contra hh
        rcases hpt with hpt|hpt <;> exact ne (by simp [pick,hpt,Pi.single_eq_of_ne' hh])
      subst t
      exact hat
  refine ⟨⟨d,hd⟩,?_⟩
  let W := span ℝ (Set.range q)
  obtain ⟨b,hb,_hB,hInd⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range d)
  let n := Module.finrank ℝ (span ℝ (Set.range d))
  let p (i : Fin n) : S := (hb i).choose
  have hp (i : Fin n) : d (p i) = b i := (hb i).choose_spec
  let v : S ⊕ Fin n → Row K S := Sum.elim target (fun i => q (pick (p i)))
  have htgt : LinearIndependent ℝ (target (K:=K) (S:=S)) := targets_independent
  have hL : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr (fun x hx => ?_)
    rw [Fintype.sum_sum_type] at hx
    change (∑ s, x (.inl s) • target s) + ∑ i, x (.inr i) • q (pick (p i)) = 0 at hx
    let fst := LinearMap.fst ℝ (Marginal K) (Interaction S)
    have hπ := congrArg fst hx
    simp only [map_add,map_sum,map_smul,map_zero] at hπ
    have H₁ (s : S) : fst (target s) = 0 := rfl
    have H₂ (i : Fin n) : fst (q (pick (p i))) = b i := hp i
    simp only [H₁,H₂,smul_zero,sum_const_zero,zero_add] at hπ
    have hright := Fintype.linearIndependent_iff.mp hInd _ hπ
    have hleft := Fintype.linearIndependent_iff.mp htgt (fun s => x (.inl s)) (by
      simpa [hright] using hx)
    intro j
    cases j with
    | inl s => exact hleft s
    | inr i => exact hright i
  have hsub : span ℝ (Set.range v) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨s,rfl⟩
    cases s with
    | inl s => exact ht s
    | inr i => exact subset_span (Set.mem_range_self _)
  have hle : Fintype.card S + n ≤ Module.finrank ℝ W := by
    have hh := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hL,Fintype.card_sum,Fintype.card_fin] at hh
    exact hh
  exact (Nat.add_le_add_left (minRank_le A hd) _).trans (hle.trans (finrank_range_le_card q))

/-- Two polarities for a row in a marginal basis and one for any other
target suffice; nothing is assumed about physical realization here. -/
def Signed (A : S → Marginal K → Prop) (q : Row K S) : Prop :=
  ∃ s, A s q.1 ∧ (q.2 = Pi.single s 1 ∨ q.2 = Pi.single s (-1))

theorem upper_signed_query_bound (A : S → Marginal K → Prop) (h : ∃ d, Lift A d) :
    ∃ (J : Type (max u v)) (_ : Fintype J) (q : J → Row K S),
      (∀ j, Signed A (q j)) ∧
      (∀ s, target (K:=K) s ∈ span ℝ (Set.range q)) ∧
      Fintype.card J = Fintype.card S + minRank A := by
  obtain ⟨d,hd,hr⟩ := minRank_attained A h
  let D : Finset (Marginal K) := Finset.univ.image d
  obtain ⟨B,hBD,_hCard,hspan,hLI⟩ := exists_finset_span_eq_linearIndepOn ℝ (D : Set (Marginal K))
  have hD : (D : Set (Marginal K)) = Set.range d := by ext x; simp [D]
  have hset : ∀ b : B, (b : Marginal K) ∈ Set.range d := by
    intro b
    rw [← hD]
    exact hBD b.property
  let p (b : B) : S := (hset b).choose
  have hp (b : B) : d (p b) = b := (hset b).choose_spec
  let J := S ⊕ B
  let q : J → Row K S := Sum.elim (fun s => (d s, Pi.single s 1))
    (fun b => (d (p b), Pi.single (p b) (-1)))
  refine ⟨J,inferInstance,q,?_,?_,?_⟩
  · intro j
    cases j with
    | inl s => exact ⟨s,hd s,Or.inl rfl⟩
    | inr b => exact ⟨p b,hd _,Or.inr rfl⟩
  · let W := span ℝ (Set.range q)
    let e := LinearMap.inl ℝ (Marginal K) (Interaction S)
    have hB (b : B) : e b ∈ W := by
      have hplus : q (.inl (p b)) ∈ W := subset_span (Set.mem_range_self _)
      have hminus : q (.inr b) ∈ W := subset_span (Set.mem_range_self _)
      have hx := W.smul_mem (1/2:ℝ) (W.add_mem hplus hminus)
      have he : (1/2:ℝ) • (q (.inl (p b)) + q (.inr b)) = e b := by
        apply Prod.ext
        · ext i
          change (1/2:ℝ) * (d (p b) i + d (p b) i) = b.1 i
          rw [hp]
          ring
        · ext i
          change (1/2:ℝ) * ((Pi.single (p b) (1:ℝ) : S → ℝ) i + (Pi.single (p b) (-1:ℝ) : S → ℝ) i) = 0
          by_cases h : i = p b
          · subst i; simp
          · simp [h,Pi.single_eq_of_ne]
      rwa [he] at hx
    have hm : span ℝ (B : Set (Marginal K)) ≤ W.comap e := by
      exact span_le.mpr (fun x hx => hB ⟨x,hx⟩)
    intro s
    have hds : d s ∈ span ℝ (B : Set (Marginal K)) := by
      rw [hspan,hD]
      exact subset_span (Set.mem_range_self s)
    have hh := W.sub_mem (subset_span (Set.mem_range_self (.inl s))) (hm hds)
    change q (.inl s) - e (d s) ∈ W at hh
    simpa [q,target,e] using hh
  · change Fintype.card (S ⊕ B) = _
    rw [Fintype.card_sum,Fintype.card_coe]
    have hdim := finrank_span_finset_eq_card hLI
    rw [hspan,hD] at hdim
    change rowRank d = _ at hdim
    rw [hr] at hdim
    exact congrArg (Fintype.card S + ·) hdim.symm

theorem upper_query_bound (A : S → Marginal K → Prop) (h : ∃ d, Lift A d) :
    ∃ (J : Type (max u v)) (_ : Fintype J) (q : J → Row K S),
      (∀ j, Allowed A (q j)) ∧
      (∀ s, target (K:=K) s ∈ span ℝ (Set.range q)) ∧
      Fintype.card J = Fintype.card S + minRank A := by
  obtain ⟨J,inst,q,hq,ht,hr⟩ := upper_signed_query_bound A h
  exact ⟨J,inst,q,fun j => Or.inr (hq j),ht,hr⟩


end
end TIR2.CP07.V96
