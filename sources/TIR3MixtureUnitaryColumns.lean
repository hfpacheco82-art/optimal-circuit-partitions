import TIR3PartitionCut
import TIR3TreeMixtureReadout

open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11
open TIR3.RegionConnectivity TIR3.RegionReadout TIR3.RegionRestriction TIR3.RegionBoundary

namespace TIR3.MixtureUnitaryColumns
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false

open TIR3.TreePartitionExtract TIR3.TreeMixtureReadout
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

open TIR3.PartitionCut TIR3.RegionFamily TIR3.TreeConvexCover
open scoped BigOperators

theorem member_iff_literal (C : I → Finset (V × Fin 4)) (inj : Function.Injective C)
    (L : Labelling G) (R : I → Cells S → Prop)
    (P : Finset I) [DecidablePred (split M S R P)] (p : Partition R P)
    (bc : Biconn (Adjacent G)) {s t : V} (hs : Adjacent G s t)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (columns : ∀ i ∈ P, (∃ c, R i c) ∧ Conn (cellGraph S).Adj (R i) ∧
        toPointSet (regionMask M S L (R i)) = C i)
    (i : I) :
    i ∈ P ↔ ∃ k : PieceIndex (restrictLabels M S (split M S R P)),
      toPointSet (allColumn (fromLabelling L) (netSym (G := G)) (.inl k)) = C i := by
  constructor
  · intro hi
    obtain ⟨⟨c,hc⟩,conn,eq⟩ := columns i hi
    obtain ⟨k,hk⟩ := literal_of_selected M S L R P p bc hs ho i hi conn c hc
    exact ⟨k,(congrArg toPointSet hk).symm.trans eq⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,hj,H⟩ := literal_of_piece M S L R P p bc hs ho (fun i hi => (columns i hi).2.1) k
    have e : j = i := inj ((columns j hj).2.2.symm.trans ((congrArg toPointSet H).trans hk))
    exact e ▸ hj

theorem unitary_column_mass (C : I → Finset (V × Fin 4)) (inj : Function.Injective C)
    (L : Labelling G) (R : I → Cells S → Prop)
    (bc : Biconn (Adjacent G)) {s t : V} (hs : Adjacent G s t)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (w : I → ℝ) (pr : Finset I → ℝ) (hpr : Mix R w 1 pr)
    (columns : ∀ P, 0 < pr P → ∀ i ∈ P, (∃ c, R i c) ∧ Conn (cellGraph S).Adj (R i) ∧
        toPointSet (regionMask M S L (R i)) = C i) (i : I) :
    (∑ P : Finset I, if (∃ k : PieceIndex (restrictLabels M S (split M S R P)),
        toPointSet (allColumn (fromLabelling L) (netSym (G := G)) (.inl k)) = C i)
      then pr P else 0) = w i := by
  classical
  rw [← hpr.2.2.2 i]
  apply Finset.sum_congr rfl
  intro P _
  rcases (hpr.1 P).eq_or_lt with h|h
  · simp [← h]
  · have hh := member_iff_literal M S C inj L R P (hpr.2.1 P h) bc hs ho (columns P h) i
    simp [← hh,marg]

end TIR3.MixtureUnitaryColumns

#print axioms TIR3.MixtureUnitaryColumns.unitary_column_mass
