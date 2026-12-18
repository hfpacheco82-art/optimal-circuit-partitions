import TIR3OriginalClosedRigidity
import AM11V99Obstructions
import TIR3RepeatedPairColour
import AM13PhysicalLocalize
import AM13ColourLocalize

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.PhysicalPalettePaths TIR3.TricolourGraph TIR2.AM13.Colour

namespace TIR3.ClassificationBaseUnconditional
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

theorem empty_or_at_least_two (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) (b : I)
    (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hhalves : ∀ i, halfAt L s e (m i) = halfAt L t e (m i))
    (hcard : Fintype.card I = Fintype.card V + 1) :
    ((marked r).card = 0 → Set.range m = Set.range (canonMask (V := V))) ∧
      (marked r).card ≠ 1 := by
  classical
  obtain ⟨same,bal,_,_,positive,_⟩ :=
    TIR2.AM13.article_passage_localization L e s t st hend bc b r m own hm hport hhalves hcard
  constructor
  · intro hz
    have hb : m b = canonMask (.none : Option V) := by
      by_contra hn
      have hh := positive hn
      omega
    have rb : ∀ i, rc r i = lc r none → i = b := by
      intro i hi
      let X := {i : I // keepR r i = true}
      let eqv := Fintype.equivOfCardEq (α := X) (β := Fin 1) (by simp [X,bal,hz])
      have hi' : (⟨i,(keepR_true ..).mpr hi⟩ : X) =
          ⟨b,(keepR_true ..).mpr same⟩ := eqv.injective (Subsingleton.elim _ _)
      exact congrArg Subtype.val hi'
    have subset : Set.range m ⊆ Set.range (canonMask (V := V)) := by
      rintro M ⟨i,rfl⟩
      by_cases hi : rc r i = lc r none
      · exact ⟨none,(rb i hi ▸ hb).symm⟩
      · obtain ⟨v,hv⟩ :=
          TIR3.OriginalClosedRigidity.original_closed_rigidity L e s t st hend bc b r m own hm hport hhalves hcard i hi
        exact ⟨some v,hv.symm⟩
    refine Set.Subset.antisymm subset ?_
    rintro M ⟨a,rfl⟩
    cases a with
    | none => exact ⟨b,hb⟩
    | some v =>
      let p : Pt V := (v,0)
      let i := r p
      have hp : p ∈ toPointSet (m i) := (own i p).mpr rfl
      obtain ⟨a,ha⟩ := subset (show m i ∈ Set.range m from ⟨i,rfl⟩)
      have h := (canon_spec a p).mp (ha ▸ hp)
      have hv : canonOwn p = some v := TIR3.OriginalClosedRigidity.canon_corner v 0
      exact ⟨i,(hv.symm.trans h) ▸ ha.symm⟩
  · by_cases hdiff : m b = fun _ => TIR2.Amigo05.V70.starMask
    · have eqMask : m b = canonMask (.none : Option V) := hdiff
      have owners (p : Pt V) : canonOwn p = (none : Option V) ↔ r p = b := by
        rw [← canon_spec,← own,eqMask]
      have empty : marked r = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨v,hv⟩
        exact shared_isolated r none b owners (.some v) (by simp)
          (same.trans ((mem_marked r v).mp hv).symm)
      simp [empty]
    · have hs : s ∈ G.ends e := by simp [hend]
      have ht : t ∈ G.ends e := by simp [hend]
      have hcanon (a : Option V) : minimal L (canonMask a) := by
        apply closeMinimal L e st hend _ (arbitrary_canonical_open_circuit L e st hend bc a)
        cases a with
        | none => exact (halfAt_stars L s e hs).trans (halfAt_stars L t e ht).symm
        | some v => exact (halfAt_trio L s e v).trans (halfAt_trio L t e v).symm
      have hmm (i : I) := closeMinimal L e st hend _ (hm i) (hhalves i)
      exact one_marked_impossible L r m own hmm (TIR2.AM13.biconn_deleteConnected bc) hcanon
        ⟨b,(keepR_true r b).mpr same⟩ hdiff

end TIR3.ClassificationBaseUnconditional

#print axioms TIR3.ClassificationBaseUnconditional.empty_or_at_least_two
