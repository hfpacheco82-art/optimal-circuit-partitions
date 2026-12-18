import TIR3AffineArticle
import TIR3CutVertices

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators TIR3.MixtureAlgebra TIR3.MixtureTransfer TIR3.BalancedHull
open TIR3.RegionConnectivity TIR3.RegionReadout TIR3.RegionRestriction TIR3.RegionBoundary
open TIR3.TreeConvexCover TIR3.TreePartitionExtract TIR3.PartitionCut TIR3.TreeRegionGeometry

open TIR3.RegionProjection TIR3.RegionRestrictionQ TIR3.RegionAffine

namespace TIR3.RegionWeightsArticle
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

noncomputable def edgeWt {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (ho : ∀ i, ¬ Ends (M := M) s t i)
    (z : LCols (openSig L q) → ℝ) (a : J) : ℝ :=
  ∑ r : Region (cellGraph S), if contains (cellGraph S) r (bridgeVertex S a false) ∧
    ¬ contains (cellGraph S) r (bridgeVertex S a true) then project M S L st hq bc ho z r else 0

theorem coordinates {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (f : LCols (openSig L q) → ℝ) (hf : BalancedOpt L q s t f) :
    (∀ a c, c.val = TIR3.NonunitaryMasks.residual M L a → f c = edgeWt M S L st hq bc ho f a) ∧
    (∀ v c, c.val = toPointSet (singleTrio v) →
       (∀ a, Endpoint M a v → f c = 1 - edgeWt M S L st hq bc ho f a) ∧
       ((∀ a, ¬ Endpoint M a v) → f c = 1)) := by
  let z := project M S L st hq bc ho f
  have hz : z ∈ Q (cellGraph S) := projection_mem M S L st hq bc complete ho f hf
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
  have E : project M S L st hq bc ho (expectation M S L q pp) = z := by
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
  
  have eq : expectation M S L q pp = f :=
    (affine_span_inj M S L st hq bc complete ho)
      (subset_affineSpan ℝ _ (show expectation M S L q pp ∈ B (q := q) (s := s) (t := t) L from
        expectation_optimum M S L st hq bc ho pp nonneg total))
      (subset_affineSpan ℝ _ (show f ∈ B (q := q) (s := s) (t := t) L from hf)) E
  let mass (a : J) := edgeWt M S L st hq bc ho f a
  have count_cut (a : J) :
      (∑ P : Finset (Region (cellGraph S)), if a ∈ cutSet M S R P then p P else 0) = mass a := by
    refine Eq.trans ?_ (TIR3.TreeMixtureReadout.cut_mass R hp (bridgeVertex S a false) (bridgeVertex S a true))
    apply Finset.sum_congr rfl
    intro P _
    apply if_congr _ rfl rfl
    exact iff_of_eq (congrFun (cutSet_eq M S R P) a)
  have read (c : LCols (openSig L q)) :
      f c = ∑ P : Finset (Region (cellGraph S)),
        p P * indicator M S L q (· ∈ cutSet M S R P) c := by
    rw [← eq,expectation]
    exact push_sum p (cutSet M S R) (fun A => indicator M S L q (· ∈ A) c)
  constructor
  · intro a c h
    change f c = mass a
    rw [read c,← count_cut a]
    apply Finset.sum_congr rfl
    intro P _
    simp [indicator,h,TIR3.CutVertices.residual_iff,mul_ite]
  · intro v c h
    constructor
    · intro a ha
      change f c = 1 - mass a
      have per (P : Finset (Region (cellGraph S))) :
          p P * indicator M S L q (· ∈ cutSet M S R P) c =
            p P - (if a ∈ cutSet M S R P then p P else 0) := by
        have H : (∀ j, j ∈ cutSet M S R P → ¬ Endpoint M j v) ↔ a ∉ cutSet M S R P := by
          refine ⟨fun h hA => h a hA ha,fun h j hj ep => ?_⟩
          exact h (M.disjoint j a v ep ha ▸ hj)
        simp only [indicator,h,TIR3.CutVertices.trio_iff,H]
        by_cases j : a ∈ cutSet M S R P <;> simp [j]
      rw [read c,← count_cut a,Finset.sum_congr rfl (fun P _ => per P),
        Finset.sum_sub_distrib,hp.2.2.1]
    · intro h'
      rw [read c,← hp.2.2.1]
      apply Finset.sum_congr rfl
      intro P _
      have hh : ∀ a, a ∈ cutSet M S R P → ¬ Endpoint M a v := fun a _ => h' a
      simp only [indicator,h,TIR3.CutVertices.trio_iff,if_pos hh,mul_one]

theorem edgeWt_swap {X : Type*} [Fintype X] (T : SimpleGraph X) (w : Region T → ℝ)
    (hw : w ∈ Q T) (u v : X) :
    (∑ r : Region T, if contains T r u ∧ ¬ contains T r v then w r else 0) =
      ∑ r : Region T, if contains T r v ∧ ¬ contains T r u then w r else 0 := by
  classical
  have E (a b : X) :
      (∑ r : Region T, if contains T r a ∧ ¬ contains T r b then w r else 0) =
      (∑ r : Region T, if contains T r a then w r else 0) -
        (∑ r : Region T, if contains T r a ∧ contains T r b then w r else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases ha : contains T r a <;> by_cases hb : contains T r b <;> simp [ha,hb]
  have H := ((qw_iff T w).mp hw).2
  rw [E u v,E v u,H u,H v]
  simp only [and_comm]

end TIR3.RegionWeightsArticle

#print axioms TIR3.RegionWeightsArticle.coordinates
#print axioms TIR3.RegionWeightsArticle.edgeWt_swap
