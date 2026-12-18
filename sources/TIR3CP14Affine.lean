import TIR3AffineArticle
import TIR3BalancedArticle

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.TreeRegionGeometry TIR3.RegionProjection TIR3.RegionAffine

namespace TIR3.CP14Affine
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E}

abbrev EligibleIndex (q : E) := TIR3.BalancedArticle.EdgeIndex (G := G) q

/-- The affine statement for all eligible separators of the network itself. -/
theorem article_9_2_all_eligible (L : Labelling G) {s t : V} {q : E}
    (st : s ≠ t) (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G)) :
    ∃ (M : SplitSpec (I := EligibleIndex (G := G) q) (Adjacent G))
      (S : SideLabels M) (ho : ∀ i, ¬ Ends (M := M) s t i),
      (∀ a, G.ends a.val = {M.left a,M.right a}) ∧
      let F := (project M S L st hq bc ho).toAffineMap
      let B₀ := B (q := q) (s := s) (t := t) L
      let m := Fintype.card (EligibleIndex (G := G) q)
      Set.BijOn F B₀ (Q (cellGraph S)) ∧
      Set.BijOn F (affineSpan ℝ B₀) (affineSpan ℝ (Q (cellGraph S))) ∧
      Module.finrank ℝ (vectorSpan ℝ B₀) = Fintype.card (Region (cellGraph S)) - m - 1 ∧
      ((cellGraph S ≃g TIR3.PathGeometry.path (m + 1)) →
        Module.finrank ℝ (vectorSpan ℝ B₀) = m * (m + 1) / 2) ∧
      ((cellGraph S ≃g TIR3.StarGeometry.star (X := Fin m)) →
        Module.finrank ℝ (vectorSpan ℝ B₀) = 2 ^ m - 1) := by
  classical
  let D := TIR3.BalancedArticle.Eligible (G := G) q
  let N := fromLabelling L
  let f : EligibleIndex (G := G) q ↪ E := Function.Embedding.subtype D
  obtain ⟨M,ends⟩ := splitSpec_of_edges N bc f (fun i => i.property.2)
  let S := labels M (netSym (G := G)) (cubic_numbering N) bc
  have ho : ∀ i, ¬ Ends (M := M) s t i := by
    intro i H
    apply i.property.1
    apply G.simple
    change G.ends (f i) = G.ends q
    rcases H with ⟨hs',ht'⟩|⟨hs',ht'⟩
    · rw [ends,← hs',← ht',hq]
    · rw [ends,← hs',← ht',hq,Finset.pair_comm]
  have complete (u v : V) (f : E) (h : G.ends f = {u,v}) (fq : f ≠ q)
      (hs : SplitEdge (Adjacent G) u v) : ∃ a, Endpoint M a u := by
    let a : EligibleIndex (G := G) q := ⟨f,fq,⟨u,v,h,hs⟩⟩
    have H := ends a
    change G.ends f = _ at H
    have hu : u ∈ G.ends f := by rw [h]; simp
    rw [H] at hu
    exact ⟨a,by simpa [Endpoint] using hu⟩
  obtain ⟨bij,span,dim⟩ := TIR3.AffineArticle.proposition_9_2 M S L st hq bc complete ho
  exact ⟨M,S,ho,ends,bij,span,dim,
    TIR3.AffineArticle.physical_path_dimension M S L st hq bc complete ho,
    TIR3.AffineArticle.physical_star_dimension M S L st hq bc complete ho⟩

end TIR3.CP14Affine

#print axioms TIR3.CP14Affine.article_9_2_all_eligible
