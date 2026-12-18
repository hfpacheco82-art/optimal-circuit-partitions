import TIR3ActiveSides
import AM13SplitTree

open TIR2.V57.Geometry TIR2.Amigo05.V70
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.DoubleCharge
open TIR3.ActivePhysicalGraph TIR3.ActiveSides

namespace TIR3.CellSelection
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
variable (L : Labelling G) (D : Finset (V × Fin 4))
set_option linter.unusedSectionVars false

def chosen (x : Copy S) : Prop :=
  (atVertex D x.orig).Nonempty ∧ ∀ i, Endpoint M i x.orig → reads M S L D i x.orig (x.bits i)

theorem chosen_of_read {x : Copy S} {i : J} (hx : Endpoint M i x.orig)
    (h : reads M S L D i x.orig (x.bits i)) : chosen M S L D x := by
  obtain ⟨w,hn,hside,hA⟩ := h
  refine ⟨incident_support L D hA,fun j hj => ?_⟩
  have eq := M.disjoint j i x.orig hj hx
  subst j
  exact ⟨w,hn,hside,hA⟩

theorem rev_ends {x y : V} {i : J} (h : Ends (M := M) x y i) : Ends (M := M) y x i :=
  h.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)

theorem ordinary (x y : Copy S) (h : core S x y)
    (hOrd : ∀ i, ¬ Ends (M := M) x.orig y.orig i)
    (star : ∀ u, (∀ i, ¬ Endpoint M i u) → (atVertex D u).Nonempty →
      ∀ v, Adjacent G u v → A L D u v) :
    chosen M S L D x ↔ A L D x.orig y.orig := by
  classical
  by_cases hx : ∃ i, Endpoint M i x.orig
  · obtain ⟨i,hi⟩ := hx
    have hy : ¬ Endpoint M i y.orig := by
      intro hyp
      rcases hi with a|a <;> rcases hyp with b|b
      · exact h.1.1 (a.trans b.symm)
      · exact hOrd i (.inl ⟨a,b⟩)
      · exact hOrd i (.inr ⟨a,b⟩)
      · exact h.1.1 (a.trans b.symm)
    have side : S.side i y.orig = x.bits i := by
      rw [congrFun h.2 i, y.fixed i hy]
    refine ⟨fun hx => ?_,fun ha => chosen_of_read M S L D hi ⟨y.orig,hy,side,ha⟩⟩
    obtain ⟨w,hw,sw,ha⟩ := hx.2 i hi
    obtain ⟨z,_,un⟩ := S.port i x.orig hi (x.bits i)
    have eq := (un w ⟨hw,A_adj ha,sw⟩).trans (un y.orig ⟨hy,h.1,side⟩).symm
    exact eq ▸ ha
  · have H : ∀ i, ¬ Endpoint M i x.orig := fun i h => hx ⟨i,h⟩
    exact ⟨fun h' => star x.orig H h'.1 y.orig h.1,
      fun h' => ⟨incident_support L D h',fun i h'' => (H i h'').elim⟩⟩

theorem propagate (x y : Copy S) (h : core S x y)
    (star : ∀ u, (∀ i, ¬ Endpoint M i u) → (atVertex D u).Nonempty →
      ∀ v, Adjacent G u v → A L D u v)
    (pair : ∀ i u v b, Ends (M := M) u v i → reads M S L D i u b → A L D u v)
    (sync : ∀ i u v b, Ends (M := M) u v i → A L D u v →
      (reads M S L D i u b ↔ reads M S L D i v b)) :
    chosen M S L D x ↔ chosen M S L D y := by
  classical
  by_cases hPair : ∃ i, Ends (M := M) x.orig y.orig i
  · obtain ⟨i,he⟩ := hPair
    have hx : Endpoint M i x.orig := he.elim (fun h => .inl h.1) (fun h => .inr h.1)
    have hy : Endpoint M i y.orig := he.elim (fun h => .inr h.2) (fun h => .inl h.2)
    have bitEq := congrFun h.2 i
    refine ⟨fun H => ?_,fun H => ?_⟩
    · have hR := H.2 i hx
      have hA := pair i _ _ _ he hR
      exact chosen_of_read M S L D hy (bitEq ▸ (sync i _ _ _ he hA).mp hR)
    · have hR := H.2 i hy
      have he' := rev_ends M he
      have hA := pair i _ _ _ he' hR
      exact chosen_of_read M S L D hx (bitEq.symm ▸ (sync i _ _ _ he' hA).mp hR)
  · have nx : ∀ i, ¬ Ends (M := M) x.orig y.orig i := fun i H => hPair ⟨i,H⟩
    have ny : ∀ i, ¬ Ends (M := M) y.orig x.orig i := fun i H => nx i (rev_ends M H)
    have h' : core S y x := ⟨adjacent_symm G h.1, h.2.symm⟩
    exact (ordinary M S L D x y h nx star).trans
      ((⟨fun h => A_symm L D h, fun h => A_symm L D h⟩ : A L D x.orig y.orig ↔ A L D y.orig x.orig).trans (ordinary M S L D y x h' ny star).symm)

/-- Once port activation is supplied, selection descends to the actual
opened cells, including the one incident to the opening. -/
theorem whole_cell [Fintype J] [DecidableEq J]
    (cub : Cubic (Adjacent G)) (bc : Biconn (Adjacent G)) {s t : V} (hs : Adjacent G s t)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (star : ∀ u, (∀ i, ¬ Endpoint M i u) → (atVertex D u).Nonempty →
      ∀ v, Adjacent G u v → A L D u v)
    (pair : ∀ i u v b, Ends (M := M) u v i → reads M S L D i u b → A L D u v)
    (sync : ∀ i u v b, Ends (M := M) u v i → A L D u v →
      (reads M S L D i u b ↔ reads M S L D i v b))
    (x y : Copy S) (eq : x.bits = y.bits) :
    chosen M S L D x ↔ chosen M S L D y := by
  have P := (opened_cell_iff S (netSym (G := G)) (netIrr (G := G)) cub bc hs ho x y).mpr eq
  induction P with
  | refl => exact Iff.rfl
  | tail _ h ih => exact (ih (eq.trans h.1.2.symm)).trans (propagate M S L D _ _ h.1 star pair sync)

end TIR3.CellSelection

#print axioms TIR3.CellSelection.whole_cell
