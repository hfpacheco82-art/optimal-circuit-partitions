import TIR3BalancedHull
import Mathlib.Analysis.Convex.Combination

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators TIR3.MixtureAlgebra TIR3.BalancedHull

namespace TIR3.BalancedArticle
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem mem_hull (q : E) (z : LCols (openSig L q) → ℝ) :
    z ∈ convexHull ℝ (Set.range (fun A : Finset J => indicator M S L q (· ∈ A))) ↔
      ∃ p : Finset J → ℝ, (∀ A, 0 ≤ p A) ∧ (∑ A, p A) = 1 ∧ z = expectation M S L q p := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨B,w,nz,one,hw⟩
    let p A := if A ∈ B then w A else 0
    refine ⟨p,fun A => by by_cases h : A ∈ B <;> simp [p,h,nz],?_,?_⟩
    · change (∑ A : Finset J, if A ∈ B then w A else 0) = 1
      rwa [← Finset.sum_filter,show Finset.univ.filter (· ∈ B) = B by ext; simp]
    · rw [← hw,B.affineCombination_eq_linear_combination _ _ one]
      funext c
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,expectation,p,ite_mul,zero_mul]
      rw [← Finset.sum_filter,show Finset.univ.filter (· ∈ B) = B by ext; simp]
  · rintro ⟨p,hp,total,rfl⟩
    refine ⟨Finset.univ,p,fun A _ => hp A,total,?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ total]
    funext c
    simp [expectation,smul_eq_mul]

theorem theorem_9_1 {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i) :
    let H := convexHull ℝ (Set.range (fun A : Finset J => indicator M S L q (· ∈ A)))
    {z | BalancedOpt L q s t z} = H ∧ {z | ReducedBalancedOpt L q s t z} = H := by
  dsimp only
  constructor <;> ext z
  · exact (iff_cut_hull M S L st hq bc complete ho z).trans (mem_hull M S L q z).symm
  · exact (iff_cut_hull_reduced M S L st hq bc complete ho z).trans (mem_hull M S L q z).symm

abbrev Eligible (q f : E) : Prop :=
  f ≠ q ∧ ∃ u v, G.ends f = {u,v} ∧ SplitEdge (Adjacent G) u v

abbrev EdgeIndex (e : E) := {i : E // Eligible (G := G) e i}

theorem all_eligible {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) :
    ∃ (M : SplitSpec (I := EdgeIndex (G := G) q) (Adjacent G)) (S : SideLabels M),
      (∀ a, G.ends a.val = {M.left a,M.right a}) ∧
      let H := convexHull ℝ (Set.range (fun A : Finset (EdgeIndex (G := G) q) =>
        indicator M S L q (· ∈ A)))
      {z | BalancedOpt L q s t z} = H ∧ {z | ReducedBalancedOpt L q s t z} = H := by
  classical
  let D := Eligible (G := G) q
  let N := fromLabelling L
  let f : EdgeIndex (G := G) q ↪ E := Function.Embedding.subtype D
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
    let a : EdgeIndex (G := G) q := ⟨f,fq,⟨u,v,h,hs⟩⟩
    have H := ends a
    change G.ends f = _ at H
    have hu : u ∈ G.ends f := by rw [h]; simp
    rw [H] at hu
    exact ⟨a,by simpa [Endpoint] using hu⟩
  exact ⟨M,S,ends,theorem_9_1 M S L st hq bc complete ho⟩

end TIR3.BalancedArticle

#print axioms TIR3.BalancedArticle.theorem_9_1
#print axioms TIR3.BalancedArticle.all_eligible
