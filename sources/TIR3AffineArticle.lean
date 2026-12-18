import TIR3RegionAffine
import TIR3RegionRelabel

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators TIR3.MixtureAlgebra TIR3.MixtureTransfer TIR3.BalancedHull
open TIR3.TreeRegionGeometry TIR3.RegionProjection TIR3.RegionAffine

namespace TIR3.AffineArticle
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
variable {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
set_option linter.unusedSectionVars false

include complete in
theorem proposition_9_2 :
    let F := (project M S L st hq bc ho).toAffineMap
    let B₀ := B (q := q) (s := s) (t := t) L
    Set.BijOn F B₀ (Q (cellGraph S)) ∧
    Set.BijOn F (affineSpan ℝ B₀) (affineSpan ℝ (Q (cellGraph S))) ∧
    Module.finrank ℝ (vectorSpan ℝ B₀) = Fintype.card (Region (cellGraph S)) - Fintype.card J - 1 := by
  dsimp only
  have H := map_to_Q M S L st hq bc complete ho
  have map_span : (project M S L st hq bc ho) '' (affineSpan ℝ (B (q := q) (s := s) (t := t) L) :
      Set (LCols (openSig L q) → ℝ)) = (affineSpan ℝ (Q (cellGraph S)) : Set _) := by
    have H' := AffineSubspace.map_span (project M S L st hq bc ho).toAffineMap
      (B (q := q) (s := s) (t := t) L)
    exact (congrArg (fun T : AffineSubspace ℝ (Region (cellGraph S) → ℝ) => (T : Set (Region (cellGraph S) → ℝ))) H').trans (congrArg (fun t =>
      (affineSpan ℝ t : Set (Region (cellGraph S) → ℝ))) H)
  have I := affine_span_inj M S L st hq bc complete ho
  exact ⟨⟨fun _ h => H ▸ Set.mem_image_of_mem _ h,
      I.mono (subset_affineSpan ℝ _),fun _ h => H.symm ▸ h⟩,
    ⟨fun _ h => map_span ▸ Set.mem_image_of_mem _ h,I,fun _ h => map_span.symm ▸ h⟩,
    balanced_dimension M S L st hq bc complete ho⟩

include st hq bc complete ho in
theorem physical_path_dimension
    (e : cellGraph S ≃g TIR3.PathGeometry.path (Fintype.card J + 1)) :
    Module.finrank ℝ (vectorSpan ℝ (B (q := q) (s := s) (t := t) L)) =
      Fintype.card J * (Fintype.card J + 1) / 2 := by
  rw [balanced_dimension M S L st hq bc complete ho,
    ← opened_dimension M S L st hq bc ho,
    TIR3.RegionRelabel.dimension_relabel e,TIR3.PathGeometry.path_dimension]

include st hq bc complete ho in
theorem physical_star_dimension
    (e : cellGraph S ≃g TIR3.StarGeometry.star (X := Fin (Fintype.card J))) :
    Module.finrank ℝ (vectorSpan ℝ (B (q := q) (s := s) (t := t) L)) =
      2 ^ Fintype.card J - 1 := by
  rw [balanced_dimension M S L st hq bc complete ho,
    ← opened_dimension M S L st hq bc ho,
    TIR3.RegionRelabel.dimension_relabel e,TIR3.StarGeometry.star_dimension,Fintype.card_fin]

theorem path_star_dimension_distinction (m : ℕ) (hm : 3 ≤ m) :
    Module.finrank ℝ (vectorSpan ℝ (Q (TIR3.PathGeometry.path (m+1)))) <
    Module.finrank ℝ (vectorSpan ℝ (Q (TIR3.StarGeometry.star (X := Fin m)))) := by
  rw [TIR3.PathGeometry.path_dimension,TIR3.StarGeometry.star_dimension,Fintype.card_fin]
  have H (n : ℕ) : (n + 3) * ((n + 3) + 1) + 4 ≤ 2 ^ ((n + 3) + 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have e : (n+1+3)+1 = ((n+3)+1)+1 := by omega
      change ((n+1)+3) * (((n+1)+3)+1) + 4 ≤ 2 ^ (((n+1)+3)+1)
      rw [e,pow_succ]
      nlinarith
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := H n
  rw [pow_succ] at h
  have e : 3 + n = n + 3 := Nat.add_comm _ _
  rw [e]
  omega

end TIR3.AffineArticle

#print axioms TIR3.AffineArticle.proposition_9_2
#print axioms TIR3.AffineArticle.physical_path_dimension
#print axioms TIR3.AffineArticle.physical_star_dimension
#print axioms TIR3.AffineArticle.path_star_dimension_distinction
