import TIR3TreeRegionGeometry
import TIR3RegionRealize

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators TIR3.MixtureAlgebra TIR3.MixtureTransfer TIR3.BalancedHull
open TIR3.RegionConnectivity TIR3.RegionReadout TIR3.RegionRestriction TIR3.RegionBoundary
open TIR3.TreeConvexCover TIR3.TreePartitionExtract TIR3.PartitionCut TIR3.TreeRegionGeometry

namespace TIR3.RegionProjection
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

noncomputable def pts (r : Region (cellGraph S)) : Finset (V × Fin 4) :=
  toPointSet (regionMask M S L (contains (cellGraph S) r))

theorem pts_injective : Function.Injective (pts M S L) := by
  intro u v e
  have E := TIR3.RegionIdentify.regionPoints_injective M S L
    (cubic_numbering (fromLabelling L)) e
  exact Subtype.ext (Finset.ext (fun c => iff_of_eq (congrFun E c)))

noncomputable def col {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (ho : ∀ i, ¬ Ends (M := M) s t i)
    (r : Region (cellGraph S)) : LCols (openSig L q) :=
  ⟨pts M S L r, (TIR3.RegionRealize.realization M S L (contains (cellGraph S) r) r.property.2
    (show ∃ c, contains (cellGraph S) r c from r.property.1) bc st hq ho).2⟩

theorem col_unit {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (ho : ∀ i, ¬ Ends (M := M) s t i)
    (r : Region (cellGraph S)) : Unit (col M S L st hq bc ho r).val := by
  classical
  let R := contains (cellGraph S) r
  have ne : ∃ c, R c := r.property.1
  obtain ⟨k,hk⟩ := (TIR3.RegionRealize.realization M S L R r.property.2 ne bc st hq ho).1
  change Unit (toPointSet (regionMask M S L R))
  rw [hk]
  exact unit_inl M S L (boundary M S R) k

noncomputable def project {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (ho : ∀ i, ¬ Ends (M := M) s t i) :
    (LCols (openSig L q) → ℝ) →ₗ[ℝ] (Region (cellGraph S) → ℝ) where
  toFun z r := z (col M S L st hq bc ho r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem every_region_weight {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (ho : ∀ i, ¬ Ends (M := M) s t i)
    (z : Region (cellGraph S) → ℝ) (hz : z ∈ Q (cellGraph S)) :
    ∃ f, BalancedOpt L q s t f ∧ project M S L st hq bc ho f = z := by
  classical
  have hs : Adjacent G s t := ⟨st,q,hq⟩
  let R := contains (cellGraph S)
  have tree := (opened_cell_tree S (netSym (G := G)) (netIrr (G := G))
    (cubic_numbering (fromLabelling L)) bc hs ho).1
  obtain ⟨p,hp⟩ := TIR3.TreeConvexCover.mixture (cellGraph S) R tree
    (fun r => r.property.2) z hz.1 (fun r _ => r.property.1) 1 (fun v => congrFun hz.2 v)
  let pp := push p (cutSet M S R)
  have nonneg (A : Finset J) : 0 ≤ pp A := Finset.sum_nonneg (fun P _ => by
    change 0 ≤ (if cutSet M S R P = A then p P else 0)
    split <;> simp [hp.1])
  have total : ∑ A, pp A = 1 := (push_total p (cutSet M S R)).trans hp.2.2.1
  refine ⟨expectation M S L q pp,expectation_optimum M S L st hq bc ho pp nonneg total,?_⟩
  funext r
  change (∑ A, pp A * indicator M S L q (· ∈ A) (col M S L st hq bc ho r)) = z r
  change (∑ A, push p (cutSet M S R) A * _) = _
  rw [push_sum, ← hp.2.2.2 r]
  apply Finset.sum_congr rfl
  intro P _
  rcases (hp.1 P).eq_or_lt with hz0|hP
  · simp [← hz0]
  · have hh := TIR3.MixtureUnitaryColumns.member_iff_literal M S (pts M S L)
      (pts_injective M S L) L R P (hp.2.1 P hP) bc hs ho
      (fun r _ => ⟨r.property.1,r.property.2,rfl⟩) r
    rw [indicator, occurs_unit_iff M S L _ (col_unit M S L st hq bc ho r),
      occursUnit_congr M S L _ _ (cutSet_eq M S R P)]
    have W : occursUnit M S L (split M S R P) (col M S L st hq bc ho r).val ↔ r ∈ P :=
      hh.symm
    rw [if_congr W rfl rfl]
    split <;> simp

end TIR3.RegionProjection

#print axioms TIR3.RegionProjection.pts_injective
#print axioms TIR3.RegionProjection.col_unit
#print axioms TIR3.RegionProjection.every_region_weight
