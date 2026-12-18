import TIR3RegionCriterion
import TIR3RegionalAllCuts

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree
open TIR3.RegionConnectivity TIR3.RegionRestriction TIR3.RegionBoundary

namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1400000

variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
variable (R : Cells S → Prop)

def relevant (i : J) : Prop := isInternal (treeEdge M S) R i ∨ boundary M S R i

def required (i : J) : Bool := if boundary M S R i then true else false

def regionComponent (c : Cells S) (x : J → Bool) : Prop :=
  ∀ d, R d ↔ Relation.ReflTransGen
    (openLinks (treeEdge M S) {i | x i = true}) c d

theorem internal_not_boundary {i : J} (h : isInternal (treeEdge M S) R i) :
    ¬boundary M S R i := by
  rintro ⟨a,b,hab,hR⟩
  obtain ⟨p,q,hpq,hp,hq⟩ := h
  rcases (quotient_one_edge_per_index S i).2 _ _ hpq with pq|pq <;>
    rcases (quotient_one_edge_per_index S i).2 _ _ hab with ab|ab
  all_goals
    have ha : R a := by first
      | exact (show p = a from Subtype.ext (pq.1.trans ab.1.symm)) ▸ hp
      | exact (show q = a from Subtype.ext (pq.2.trans ab.2.symm)) ▸ hq
      | exact (show p = a from Subtype.ext (pq.1.trans ab.2.symm)) ▸ hp
      | exact (show q = a from Subtype.ext (pq.2.trans ab.1.symm)) ▸ hq
    have hb : R b := by first
      | exact (show p = b from Subtype.ext (pq.1.trans ab.1.symm)) ▸ hp
      | exact (show q = b from Subtype.ext (pq.2.trans ab.2.symm)) ▸ hq
      | exact (show p = b from Subtype.ext (pq.1.trans ab.2.symm)) ▸ hp
      | exact (show q = b from Subtype.ext (pq.2.trans ab.1.symm)) ▸ hq
    exact hR (iff_of_true ha hb)

theorem region_iff_mask (c : Cells S) (hc : R c) (conn : Conn (cellGraph S).Adj R)
    (x : J → Bool) :
    regionComponent M S R c x ↔ maskOk (relevant M S R) (required M S R) x := by
  rw [regionComponent,physical_tree_region M S R c hc conn]
  constructor
  · rintro ⟨hi,hb⟩ i (h | h)
    · have ht : ¬x i = true := hi i h
      cases hx : x i <;> simp_all [required,internal_not_boundary M S R h]
    · simpa [required,h] using hb i h
  · intro H
    refine ⟨fun i hi => ?_,fun i hb => ?_⟩
    · have h := H i (Or.inl hi)
      change ¬x i = true
      simp [required, internal_not_boundary M S R hi] at h
      simp [h]
    · simpa [required,hb] using H i (Or.inr hb)

theorem proposition_11_2 (c : Cells S) (hc : R c) (conn : Conn (cellGraph S).Adj R)
    (q : J → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (r : ℝ) :
    (∃ p : (J → Bool) → ℝ, IsLaw p ∧ (∀ i, boolMarg p i = q i) ∧
      event p (regionComponent M S R c) = r) ↔
      max 0 (1-∑ i : {i // relevant M S R i}, violationMarg (required M S R) q i.val) ≤ r ∧
        r ≤ 1 ∧ (∀ i, relevant M S R i → r ≤ 1-violationMarg (required M S R) q i) := by
  rw [show regionComponent M S R c = maskOk (relevant M S R) (required M S R)
    from funext fun x => propext (region_iff_mask M S R c hc conn x)]
  exact complete_cut_range _ _ q hq h1 r

#print axioms internal_not_boundary
#print axioms region_iff_mask
#print axioms proposition_11_2
end
end TIR3.MetricMoments
