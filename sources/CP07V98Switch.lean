import M08V88LiteralRows
import CP07V96Incidence

namespace CP07V98
open scoped BigOperators
set_option linter.unusedSectionVars false
open TIR2.CP07.V96
noncomputable section

variable {P A B : Type*} [Fintype P] [DecidableEq P]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

variable (left : P → A) (right : P → B)
variable (takeL : A → Bool) (takeR : B → Bool)

abbrev SwitchIndex := {a : A // takeL a = false} ⊕ {b : B // takeR b = true}

def switchOwner (align : ∀ p, takeL (left p) = takeR (right p)) :
    P → SwitchIndex takeL takeR := fun p =>
  if h : takeL (left p) = true then .inr ⟨right p, (align p).symm.trans h⟩
  else .inl ⟨left p, by cases e : takeL (left p) <;> simp_all⟩

theorem switchOwner_left (align : ∀ p, takeL (left p) = takeR (right p))
    (p : P) (a : {a : A // takeL a = false}) :
    switchOwner left right takeL takeR align p = .inl a ↔ left p = a.val := by
  unfold switchOwner
  split_ifs with h
  · have H : left p ≠ a.val := by
      intro e
      rw [e,a.property] at h
      contradiction
    simp [H]
  · simp [Subtype.ext_iff]

theorem switchOwner_right (align : ∀ p, takeL (left p) = takeR (right p))
    (p : P) (b : {b : B // takeR b = true}) :
    switchOwner left right takeL takeR align p = .inr b ↔ right p = b.val := by
  unfold switchOwner
  split_ifs with h
  · simp [Subtype.ext_iff]
  · have H : right p ≠ b.val := by
      intro e
      rw [align p,e,b.property] at h
      exact h rfl
    simp [H]

variable {E : Type*} (sig : P → E → ZMod 2)

/-- The chosen index still names exactly its original physical circuit. -/
theorem literal_switch_feasible
    (align : ∀ p, takeL (left p) = takeR (right p))
    (C : A → TIR2.M08.V88.LCols sig) (D : B → TIR2.M08.V88.LCols sig)
    (hC : ∀ a p, p ∈ (C a).val ↔ left p = a)
    (hD : ∀ b p, p ∈ (D b).val ↔ right p = b) :
    ∃ z, TIR2.M08.V88.LiteralFeasible sig z ∧
        (∑ c, z c) = (Fintype.card (SwitchIndex takeL takeR) : ℝ) ∧
        ∀ f : TIR2.M08.V88.LCols sig → ℝ, (∑ c, z c * f c) =
          (∑ a : {a : A // takeL a = false}, f (C a.val)) +
          (∑ b : {b : B // takeR b = true}, f (D b.val)) := by
  classical
  let U := switchOwner left right takeL takeR align
  let W : SwitchIndex takeL takeR → TIR2.M08.V88.LCols sig
    | .inl a => C a.val
    | .inr b => D b.val
  have indexed (c : SwitchIndex takeL takeR) (p : P) : p ∈ (W c).val ↔ U p = c := by
    cases c with
    | inl a => exact (hC a p).trans (switchOwner_left left right takeL takeR align p a).symm
    | inr b => exact (hD b p).trans (switchOwner_right left right takeL takeR align p b).symm
  have inj : Function.Injective W := by
    intro a b he
    obtain ⟨p,hp⟩ := (W a).property.1
    have hq : p ∈ (W b).val := he ▸ hp
    exact ((indexed a p).mp hp).symm.trans ((indexed b p).mp hq)
  let emb : SwitchIndex takeL takeR ↪ TIR2.M08.V88.LCols sig := ⟨W,inj⟩
  obtain ⟨z,hz,hvalue,hzapply⟩ := TIR2.M08.V88.witness_partition sig U emb indexed
  refine ⟨z,hz,hvalue,fun f => ?_⟩
  simp_rw [hzapply,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  rw [show Finset.univ.filter (fun c => c ∈ Finset.univ.map emb) = Finset.univ.map emb by
    ext c; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ c)]
  rw [Finset.sum_map, Fintype.sum_sum_type]
  rfl

/-- Component syndrome is the sum of the unchanged occurrence syndromes,
regardless of which partition is used to decompose the component. -/
theorem sum_component_fibres {X : Type*} [Fintype X] [DecidableEq X]
    (o : P → X) (take : X → Bool) (g : P → ZMod 2) :
    (∑ x ∈ Finset.univ.filter (fun x => take x = true),
      ∑ p ∈ Finset.univ.filter (fun p => o p = x), g p) =
      ∑ p ∈ Finset.univ.filter (fun p => take (o p) = true), g p := by
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
    Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.filter (fun x => take x = true)) o g

/-- Two nonzero distinguished passage syndromes cannot fall in different
components if every other piece has vanishing syndrome. This statement
uses one fixed coordinate detecting the nonzero common syndrome. -/
theorem passages_same_component
    (align : ∀ p, takeL (left p) = takeR (right p))
    (a : A) (b : B) (g : P → ZMod 2)
    (hL : ∀ x : A, (∑ p ∈ Finset.univ.filter (fun p => left p = x), g p) = if x = a then 1 else 0)
    (hR : ∀ x : B, (∑ p ∈ Finset.univ.filter (fun p => right p = x), g p) = if x = b then 1 else 0) :
    takeL a = takeR b := by
  have U : (Finset.univ.filter (fun p => takeL (left p) = true)) =
      (Finset.univ.filter (fun p => takeR (right p) = true)) := by ext p; simp [align p]
  have E := sum_component_fibres left takeL g
  have H := sum_component_fibres right takeR g
  rw [U, ← H] at E
  simp_rw [hL,hR,Finset.sum_ite_eq'] at E
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at E
  cases L : takeL a <;> cases R : takeR b <;> simp [L,R] at *

/-- For an actual connected component, its selector always agrees on the
two owners of an occurrence. -/
theorem overlap_component_aligned
    (k : Components (Sum.inl ∘ left : P → A ⊕ B) (Sum.inr ∘ right)) (p : P) :
    (component (Sum.inl ∘ left : P → A ⊕ B) (Sum.inr ∘ right) (.inl (left p)) = k) ↔
    (component (Sum.inl ∘ left : P → A ⊕ B) (Sum.inr ∘ right) (.inr (right p)) = k) := by
  exact Iff.of_eq (congrArg (fun c => c = k)
    (component_edge (Sum.inl ∘ left : P → A ⊕ B) (Sum.inr ∘ right) p))

theorem subtype_single_indicator {X : Type*} [Fintype X] [DecidableEq X]
    (t : X → Bool) (z : Bool) (x : X) :
    (∑ a : {a // t a = z}, if a.val = x then (1:ℝ) else 0) =
      if t x = z then 1 else 0 := by
  classical
  by_cases h : t x = z
  · rw [if_pos h, Finset.sum_eq_single (⟨x,h⟩ : {a // t a = z})]
    · simp
    · intro a _ ha
      simp [show a.val ≠ x from fun e => ha (Subtype.ext e)]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    have hn : a.val ≠ x := by
      intro e
      exact h (by rw [← e]; exact a.property)
    rw [if_neg hn]

/-- If the two eligible passage labels occur on the same side of the
component selector, switching preserves a unit of actual passage mass. -/
theorem literal_switch_keeps_passage
    (align : ∀ p, takeL (left p) = takeR (right p))
    (C : A → TIR2.M08.V88.LCols sig) (D : B → TIR2.M08.V88.LCols sig)
    (hC : ∀ a p, p ∈ (C a).val ↔ left p = a)
    (hD : ∀ b p, p ∈ (D b).val ↔ right p = b)
    (a : A) (b : B) (same : takeL a = takeR b) (flag : TIR2.M08.V88.LCols sig → ℝ)
    (hL : ∀ x, flag (C x) = if x = a then 1 else 0)
    (hR : ∀ x, flag (D x) = if x = b then 1 else 0) :
    ∃ z, TIR2.M08.V88.LiteralFeasible sig z ∧
      (∑ c, z c) = (Fintype.card (SwitchIndex takeL takeR) : ℝ) ∧
      (∑ c, z c * flag c) = 1 := by
  obtain ⟨z,hz,hvalue,hsum⟩ := literal_switch_feasible left right takeL takeR sig align C D hC hD
  refine ⟨z,hz,hvalue,?_⟩
  rw [hsum flag]
  simp_rw [hL,hR,subtype_single_indicator, same]
  cases takeR b <;> norm_num


theorem bool_parts {X : Type*} [Fintype X] (t : X → Bool) :
    Fintype.card {x : X // t x = false} + Fintype.card {x : X // t x = true} = Fintype.card X := by
  let eqv : ({x : X // t x = false} ⊕ {x : X // t x = true}) ≃ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : t x = false then .inl ⟨x,h⟩ else .inr ⟨x,by cases e : t x <;> simp_all⟩
      left_inv := by
        intro x
        cases x with
        | inl a => simp [a.property]
        | inr b => simp [b.property]
      right_inv := by intro x; dsimp; split <;> rfl }
  simpa [Fintype.card_sum] using Fintype.card_congr eqv

/-- Two optimal physical partitions with permitted component switches force
equal counts component by component. The upper bound is the actual literal
LP upper bound (not a bound assumed on the switched partitions). -/
theorem literal_component_balance
    (align : ∀ p, takeL (left p) = takeR (right p))
    (C : A → TIR2.M08.V88.LCols sig) (D : B → TIR2.M08.V88.LCols sig)
    (hC : ∀ a p, p ∈ (C a).val ↔ left p = a)
    (hD : ∀ b p, p ∈ (D b).val ↔ right p = b)
    (hcount : Fintype.card A = Fintype.card B)
    (a : A) (b : B) (same : takeL a = takeR b) (flag : TIR2.M08.V88.LCols sig → ℝ)
    (hL : ∀ x, flag (C x) = if x = a then 1 else 0)
    (hR : ∀ x, flag (D x) = if x = b then 1 else 0)
    (hmax : ∀ z, TIR2.M08.V88.LiteralFeasible sig z →
      (∑ c, z c * flag c) = 1 → (∑ c, z c) ≤ (Fintype.card A : ℝ)) :
    Fintype.card {a : A // takeL a = true} = Fintype.card {b : B // takeR b = true} := by
  classical
  obtain ⟨z,hz,hval,hflag⟩ := literal_switch_keeps_passage left right takeL takeR sig align C D hC hD
    a b same flag hL hR
  obtain ⟨w,hw,hwval,hwflag⟩ := literal_switch_keeps_passage right left takeR takeL sig
    (fun p => (align p).symm) D C hD hC b a same.symm flag hR hL
  have H := hmax z hz hflag
  have J := hmax w hw hwflag
  rw [hval] at H
  rw [hwval] at J
  have H' : Fintype.card (SwitchIndex takeL takeR) ≤ Fintype.card A := by exact_mod_cast H
  have J' : Fintype.card (SwitchIndex takeR takeL) ≤ Fintype.card A := by exact_mod_cast J
  have p := bool_parts takeL
  have q := bool_parts takeR
  simp only [SwitchIndex,Fintype.card_sum] at H' J'
  omega


/-- Two optimal unit-passage partitions can be switched on any aligned
component without changing the optimum value. The selected port syndrome
is computed on the physical occurrences, not on abstract labels. -/
theorem literal_component_switch_optimum
    (align : ∀ p, takeL (left p) = takeR (right p))
    (C : A → TIR2.M08.V88.LCols sig) (D : B → TIR2.M08.V88.LCols sig)
    (hC : ∀ a p, p ∈ (C a).val ↔ left p = a)
    (hD : ∀ b p, p ∈ (D b).val ↔ right p = b)
    (hcount : Fintype.card A = Fintype.card B)
    (a : A) (b : B) (g : P → ZMod 2)
    (hL : ∀ x : A, (∑ p ∈ (C x).val, g p) = if x = a then 1 else 0)
    (hR : ∀ x : B, (∑ p ∈ (D x).val, g p) = if x = b then 1 else 0)
    (hmax : ∀ z, TIR2.M08.V88.LiteralFeasible sig z →
      (∑ c, z c * (if (∑ p ∈ c.val, g p) = 1 then 1 else 0)) = 1 →
      (∑ c,z c) ≤ (Fintype.card A : ℝ)) :
    ∃ z, TIR2.M08.V88.LiteralFeasible sig z ∧
      (∑ c, z c * (if (∑ p ∈ c.val, g p) = 1 then 1 else 0)) = 1 ∧
      (∑ c,z c) = (Fintype.card A : ℝ) := by
  classical
  have E (x : A) : (Finset.univ.filter (fun p => left p = x)) = (C x).val := by
    ext p; simp [hC]
  have F (x : B) : (Finset.univ.filter (fun p => right p = x)) = (D x).val := by
    ext p; simp [hD]
  have same := passages_same_component left right takeL takeR align a b g
    (fun x => by rw [E x]; exact hL x) (fun x => by rw [F x]; exact hR x)
  let flag : TIR2.M08.V88.LCols sig → ℝ :=
    fun c => if (∑ p ∈ c.val, g p) = 1 then 1 else 0
  have L (x : A) : flag (C x) = if x = a then 1 else 0 := by
    dsimp [flag]; rw [hL x]; split <;> simp
  have R (x : B) : flag (D x) = if x = b then 1 else 0 := by
    dsimp [flag]; rw [hR x]; split <;> simp
  have eqcount := literal_component_balance left right takeL takeR sig align C D
    hC hD hcount a b same flag L R hmax
  obtain ⟨z,hz,hvalue,hflag⟩ := literal_switch_keeps_passage left right takeL takeR sig
    align C D hC hD a b same flag L R
  refine ⟨z,hz,hflag,?_⟩
  have ec : Fintype.card (SwitchIndex takeL takeR) = Fintype.card A := by
    unfold SwitchIndex
    rw [Fintype.card_sum,← eqcount,bool_parts]
  rw [hvalue,ec]


end
end CP07V98
