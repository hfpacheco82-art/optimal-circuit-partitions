import AM11V97Overlap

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

/-- The non-separator opening reads one and only one of the retained right
columns, not one of the cancelled trios. -/
theorem right_passage (sym : Symmetric adj) (irr : Irreflexive adj)
    {s t : V} (hs : adj s t) (hopen : ∀ i, ¬ Ends (M := M) s t i) :
    ∃ (j k : Fin 3) (q : Right L),
      N.nbr s j = t ∧ N.nbr t k = s ∧
      (∀ c : AllIndex L, flagAt (allColumn N sym c s) j = true ↔ c = rightIndex L q) ∧
      (∀ c : AllIndex L, flagAt (allColumn N sym c t) k = true ↔ c = rightIndex L q) := by
  obtain ⟨j,hj⟩ := (N.adjNbr _ _).mp hs
  obtain ⟨k,hk⟩ := (N.adjNbr _ _).mp (sym hs)
  obtain ⟨q,hq₁,hq₂⟩ := unique_opened_part (L := L) N sym irr j k hj hk hopen
  rcases q with b | i | u
  · exact ⟨j,k,.inl b,hj,hk,hq₁,hq₂⟩
  · exact ⟨j,k,.inr i,hj,hk,hq₁,hq₂⟩
  · have H := (hq₁ (.inr (.inr u))).mpr rfl
    simp [allColumn] at H

theorem piece_count (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) :
    Fintype.card (PieceIndex L) = Fintype.card I + 1 := by
  classical
  letI : Nonempty V := ⟨s⟩
  rw [Fintype.card_coe]
  simpa using seen_card L (enlarge_connected_of_open L sym irr cub bc hs hopen) Finset.univ

theorem right_closed_count (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (q : Right L) :
    Fintype.card {b : Right L // b ≠ q} = 2 * Fintype.card I := by
  classical
  have H := Fintype.card_congr (Equiv.optionSubtypeNe q)
  rw [Fintype.card_option,Fintype.card_sum,piece_count L sym irr cub bc hs hopen] at H
  omega

variable {A B P : Type*} [Fintype P]
private theorem component_map (e : A ≃ B) [Fintype A] [Fintype B] (l r : P → A)
    {u v : A} (h : component l r u = component l r v) :
    component (e ∘ l) (e ∘ r) (e u) = component (e ∘ l) (e ∘ r) (e v) := by
  have H : Relation.EqvGen (Step l r) u v := Quotient.exact h
  clear h
  induction H with
  | rel x y hx =>
    obtain ⟨p,rfl,rfl⟩ := hx
    exact component_edge _ _ p
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- Relabel the actual pieces by the indices consumed by the v97 spectrum
theorem. The two passage vertices are sent to the respective none. -/
def openedLabels (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (q : Right L) :
    Nodes L ≃ CP07V97.OpenVertices (2 * Fintype.card I) := by
  classical
  let el : Marked M ≃ Fin (2 * Fintype.card I) :=
    Fintype.equivOfCardEq (by rw [endpoints_card,Fintype.card_fin])
  let er : {b : Right L // b ≠ q} ≃ Fin (2 * Fintype.card I) :=
    Fintype.equivOfCardEq (by rw [right_closed_count L sym irr cub bc hs hopen q,Fintype.card_fin])
  exact Equiv.sumCongr (Equiv.optionCongr el)
    ((Equiv.optionSubtypeNe q).symm.trans (Equiv.optionCongr er))

@[simp] theorem openedLabels_left (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (q : Right L) :
    openedLabels L sym irr cub bc hs hopen q (.inl none) = .inl none := rfl

@[simp] theorem openedLabels_right (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (q : Right L) :
    openedLabels L sym irr cub bc hs hopen q (.inr q) = .inr none := by
  classical
  unfold openedLabels
  simp

/-- The incidence spectrum on real physical occurrences of the two v88
partitions, after cancelling unmarked trios. Both passages are provided by
the opening and the construction. No overlap/rank hypothesis remains. -/
theorem physical_split_spectrum [Nonempty I] (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) :
    ∃ (j k : Fin 3) (q : Right L),
      N.nbr s j = t ∧ N.nbr t k = s ∧
      (∀ c : AllIndex L, flagAt (allColumn N sym c s) j = true ↔ c = rightIndex L q) ∧
      (∀ c : AllIndex L, flagAt (allColumn N sym c t) k = true ↔ c = rightIndex L q) ∧
      let e := openedLabels L sym irr cub bc hs hopen q
      let l := e ∘ lft L
      let r := e ∘ rgt L N sym irr
      (∀ d : ℤ,
        (∃ h : Retained M → Bit, CP07V97.effect (incidence l r h) = d) ↔
          -(2 * (Fintype.card I : ℤ)) ≤ d ∧ d ≤ 2 * (Fintype.card I : ℤ)) ∧
      Module.finrank Bit (LinearMap.range (incidence l r)) = 4 * Fintype.card I + 1 := by
  obtain ⟨j,k,q,hj,hk,hl,hr⟩ := right_passage L N sym irr hs hopen
  refine ⟨j,k,q,hj,hk,hl,hr,?_⟩
  dsimp only
  let e := openedLabels L sym irr cub bc hs hopen q
  let l := lft L
  let r := rgt L N sym irr
  have conn (u v) : component (e ∘ l) (e ∘ r) u =
      component (e ∘ l) (e ∘ r) v := by
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨v,rfl⟩ := e.surjective v
    exact component_map e l r (retained_overlap_connected L N sym irr cub bc hs hopen u v)
  exact ⟨fun d => (CP07V97.connected_occurrence_spectrum _ _ conn d).trans (CP07V97.v97_spectrum _ d),
    CP07V97.v97_connected_overlap_rank _ _ conn⟩

#print axioms right_passage
#print axioms physical_split_spectrum
end
end TIR2.AM11.V97
