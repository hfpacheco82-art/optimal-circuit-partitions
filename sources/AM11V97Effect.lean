import AM11V97Reads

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

def reading (H : Finset (V × Fin 4)) (m : V → Mask) : ℕ :=
  if Odd (H ∩ points m).card then 1 else 0

def literalClosedEffect (sym : Symmetric adj) (q : Right L) (H : Finset (V × Fin 4)) : ℤ := by
  classical
  exact ((∑ v : V, reading H (TMask v) : ℕ) : ℤ) -
    ((∑ c : AllIndex L, if c = rightIndex L q then 0 else reading H (allColumn N sym c) : ℕ) : ℤ)

private theorem sum_cancel (sym : Symmetric adj) (q : Right L) (H : Finset (V × Fin 4)) :
    literalClosedEffect L N sym q H =
      ((∑ v : Marked M, reading H (leftMask (some v)) : ℕ) : ℤ) -
      ((∑ b : {b : Right L // b ≠ q}, reading H (allColumn N sym (rightIndex L b.val)) : ℕ) : ℤ) := by
  classical
  let common : TrioIndex M → ℕ := fun t => reading H (TMask t.val)
  let fn : V → ℕ := fun v => reading H (TMask v)
  let marked : Marked M → ℕ := fun v => fn v.val
  let R : Right L → ℕ := fun b => if b = q then 0 else reading H (allColumn N sym (rightIndex L b))
  have A : (∑ v : V, fn v) = (∑ v : Marked M, marked v) + ∑ t : TrioIndex M, common t := by
    let e : Marked M ⊕ TrioIndex M ≃ V :=
      (Equiv.sumCongr (.refl _) (by
        exact Equiv.subtypeEquivRight (fun v => not_exists.symm))).trans
        (Equiv.sumCompl (fun v => ∃ i, Endpoint M i v))
    rw [← Fintype.sum_equiv e (Sum.elim marked common) fn (by intro x; cases x <;> rfl)]
    exact Fintype.sum_sum_type _
  have B : (∑ c : AllIndex L, if c = rightIndex L q then 0 else reading H (allColumn N sym c)) =
      (∑ b : Right L, R b) + ∑ t : TrioIndex M, common t := by
    let e : Right L ⊕ TrioIndex M ≃ AllIndex L := Equiv.sumAssoc _ _ _
    rw [← Fintype.sum_equiv e (Sum.elim R common) _ (by
      rintro ((b|i)|t) <;> rcases q with (c|j) <;> simp [e,R,common,rightIndex,allColumn])]
    exact Fintype.sum_sum_type _
  have C : (∑ b : Right L, R b) =
      ∑ b : {b : Right L // b ≠ q}, reading H (allColumn N sym (rightIndex L b.val)) := by
    let e := Equiv.optionSubtypeNe q
    rw [← Fintype.sum_equiv e (R ∘ e) R (by intro; rfl),Fintype.sum_option]
    simp [R,e]
    apply Finset.sum_congr rfl
    intro b _
    exact if_neg b.property
  unfold literalClosedEffect
  change ((∑ v, fn v : ℕ) : ℤ) - _ = _
  rw [A,B,C]
  simp only [marked,fn,leftMask]
  push_cast
  ring

private theorem parity_odd (n : ℕ) : (n : Bit) = 1 ↔ Odd n := by
  letI : Fact (1 < 2) := ⟨by decide⟩
  rw [Nat.odd_iff]
  constructor
  · intro h
    simpa only [ZMod.val_natCast,ZMod.val_one] using congrArg (ZMod.val : Bit → ℕ) h
  · intro h
    apply ZMod.val_injective 2
    simpa only [ZMod.val_natCast,ZMod.val_one] using h

private theorem incidence_relabel {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    (e : A ≃ B) (l r : P → A) (h : P → Bit) (a : A) :
    incidence (e ∘ l) (e ∘ r) h (e a) = incidence l r h a := by
  classical
  change ((∑ p : P, _ • edgeVec _ _ p) : B → Bit) (e a) =
    ((∑ p : P, _ • edgeVec _ _ p) : A → Bit) a
  rw [Finset.sum_apply,Finset.sum_apply]
  simp [edgeVec]

theorem selected_effect (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (q : Right L) (H : Finset (V × Fin 4)) :
    let e := openedLabels L sym irr cub bc hs hopen q
    let f : Retained M → Bit := fun p => if p.val ∈ H then 1 else 0
    CP07V97.effect (incidence (e ∘ lft L) (e ∘ rgt L N sym irr) f) =
      literalClosedEffect L N sym q H := by
  classical
  let e := openedLabels L sym irr cub bc hs hopen q
  let f : Retained M → Bit := fun p => if p.val ∈ H then 1 else 0
  let u := incidence (e ∘ lft L) (e ∘ rgt L N sym irr) f
  change CP07V97.effect u = _
  let el : Marked M ≃ Fin (2 * Fintype.card I) :=
    Fintype.equivOfCardEq (by rw [endpoints_card,Fintype.card_fin])
  let er : {b : Right L // b ≠ q} ≃ Fin (2 * Fintype.card I) :=
    Fintype.equivOfCardEq (by rw [right_closed_count L sym irr cub bc hs hopen q,Fintype.card_fin])
  have elt (v : Marked M) : e (.inl (some v)) = .inl (some (el v)) := rfl
  have ert (b : {b : Right L // b ≠ q}) : e (.inr b.val) = .inr (some (er b)) := by
    change (openedLabels L sym irr cub bc hs hopen q) _ = _
    simp [openedLabels,Equiv.optionSubtypeNe_symm_of_ne b.property,er]
  have LH (v : Marked M) :
      u (.inl (some (el v))) = ((H ∩ points (leftMask (some v))).card : Bit) := by
    rw [← elt]
    change incidence (e ∘ lft L) (e ∘ rgt L N sym irr) f _ = _
    exact (incidence_relabel e _ _ f _).trans ((incidence_selected L N sym irr H (some v) q).1)
  have RH (b : {b : Right L // b ≠ q}) :
      u (.inr (some (er b))) = ((H ∩ points (allColumn N sym (rightIndex L b.val))).card : Bit) := by
    rw [← ert]
    change incidence (e ∘ lft L) (e ∘ rgt L N sym irr) f _ = _
    exact (incidence_relabel e _ _ f _).trans ((incidence_selected L N sym irr H none b.val).2)
  rw [sum_cancel]
  unfold CP07V97.effect CP07V97.leftCount CP07V97.rightCount
  rw [Finset.card_filter,Finset.card_filter,
    ← Fintype.sum_equiv el (fun v => reading H (leftMask (some v))) _ (by
      intro v; rw [LH]; simp [reading,parity_odd]),
    ← Fintype.sum_equiv er (fun b => reading H (allColumn N sym (rightIndex L b.val))) _ (by
      intro b; rw [RH]; simp [reading,parity_odd])]

private theorem bit_zero_or_one (x : Bit) : x = 0 ∨ x = 1 := by decide +revert

/-- The mask domain in the spectrum is exact, with no modelling surplus:
every vector on retained occurrences extends to a physical finite mask,
and arbitrary full masks cancel the unchanged trios. -/
theorem literal_effects_spectrum [Nonempty I] (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) :
    ∃ (j k : Fin 3) (q : Right L),
      N.nbr s j = t ∧ N.nbr t k = s ∧
      (∀ c : AllIndex L, flagAt (allColumn N sym c s) j = true ↔ c = rightIndex L q) ∧
      (∀ c : AllIndex L, flagAt (allColumn N sym c t) k = true ↔ c = rightIndex L q) ∧
      ∀ d : ℤ, (∃ H, literalClosedEffect L N sym q H = d) ↔
        -(2 * (Fintype.card I : ℤ)) ≤ d ∧ d ≤ 2 * (Fintype.card I : ℤ) := by
  classical
  obtain ⟨j,k,q,hj,hk,hL,hR,hspec,_⟩ := physical_split_spectrum L N sym irr cub bc hs hopen
  refine ⟨j,k,q,hj,hk,hL,hR,fun d => ?_⟩
  rw [← hspec d]
  constructor
  · rintro ⟨H,rfl⟩
    exact ⟨_,selected_effect L N sym irr cub bc hs hopen q H⟩
  · rintro ⟨f,hf⟩
    let H := (Finset.univ.filter (fun p : Retained M => f p = 1)).map
      (⟨Subtype.val,Subtype.val_injective⟩ : Retained M ↪ V × Fin 4)
    have hF : (fun p : Retained M => if p.val ∈ H then (1:Bit) else 0) = f := by
      funext p
      have hh : p.val ∈ H ↔ f p = 1 := by
        constructor
        · intro hp
          obtain ⟨q,hq,hqp⟩ := Finset.mem_map.mp hp
          have he : q = p := Subtype.ext hqp
          subst q
          exact (Finset.mem_filter.mp hq).2
        · intro hp
          exact Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
      rcases bit_zero_or_one (f p) with he|he <;> simp [hh,he]
    refine ⟨H,?_⟩
    rw [← selected_effect L N sym irr cub bc hs hopen q H,hF]
    exact hf

#print axioms selected_effect
#print axioms literal_effects_spectrum
end
end TIR2.AM11.V97
