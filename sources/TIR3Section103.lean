import TIR3OpeningBlocks
import TIR3BlockBound

open scoped BigOperators
open Relation
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge TIR2.M08.V88 TIR2.V87.AM13
open TIR3.DiamondArticle
namespace TIR3.Support
noncomputable section
open Classical
set_option maxHeartbeats 1300000

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (q : E)
variable {s t : V}

theorem meet_iff_intersection {z : Catalog L q → ℝ} (i j : Positive L q z) :
    Meet (columns L q z) i j ↔ ∃ p : V × Fin 4, p ∈ i.val.val ∧ p ∈ j.val.val := by
  unfold Meet
  apply exists_congr
  intro p
  by_cases hi : p ∈ i.val.val <;> by_cases hj : p ∈ j.val.val <;> simp [columns,char,hi,hj]

theorem support_factorization (hs : s ∈ G.ends q) (ht : t ∈ G.ends q)
    {z : Catalog L q → ℝ} (hz : FullFeasible L q s t z) :
    let col := columns L q z
    let term := termini L q s t
    (∀ i j, EqvGen (InMinimalRelation col) i j ↔ EqvGen (Meet col) i j) ∧
    ∃ (ob : (V × Fin 4) → Components col) (tb : Bool → Components col),
      LocalColumns col ob (component col) ∧
      (∀ t i, trace col (term t) i ≠ 0 → component col i = tb t) ∧
      ∀ w : Positive L q z → ℝ, FullFeasible L q s t (unrestrict L q z w) ↔
        ∀ d, BlockFeasible col ob (component col) term tb d
          (extend (component col) d (splitWeights (component col) w d)) := by
  classical
  dsimp only
  let w : Positive L q z → ℝ := fun c => z c
  have H : GlobalFeasible (columns L q z) (termini L q s t) w :=
    (literal_iff L q z s t w).1 ((original_eq_unrestrict L q z hz.1.1).symm ▸ hz)
  obtain ⟨hc,ob,tb,hl,htl,hprod⟩ := components_and_lp (columns L q z) w
    (fun c => c.2) (termini L q s t) (term_odd L q hs ht) H
  exact ⟨hc,ob,tb,hl,htl,fun w => (literal_iff L q z s t w).trans (hprod w)⟩

theorem proposition_10_3_denominator (hs : s ∈ G.ends q) (ht : t ∈ G.ends q)
    {z : Catalog L q → ℝ} (hz : FullExtreme L q s t z)
    (d : Components (columns L q z)) :
    let J := Idx (component (columns L q z)) d
    let n := Fintype.card J
    ∃ D' : ℤ, D' ≠ 0 ∧ |(D' : ℝ)| ≤ (n : ℝ) ^ ((n : ℝ)/2) ∧
      ∃ a : J → ℚ, ∀ i, (a i : ℝ) = z i.val.val ∧ (a i).den ∣ D'.natAbs := by
  classical
  dsimp only
  letI : Fintype (Components (columns L q z)) :=
    Fintype.ofSurjective (component (columns L q z)) Quot.exists_rep
  obtain ⟨_,ob,tb,hl,htl,_⟩ := support_factorization L q hs ht hz.1
  exact block_extreme_and_denominators (columns L q z) ob (component (columns L q z))
    (termini L q s t) tb d hl htl (positive_support_extreme L q hz)

/-- The determinant in Proposition 10.3 comes from a selected square
matrix of active rows of the actual local LP, not merely an integer bound. -/
theorem proposition_10_3_active_minor (hs : s ∈ G.ends q) (ht : t ∈ G.ends q)
    {z : Catalog L q → ℝ} (hz : FullExtreme L q s t z)
    (d : Components (columns L q z)) :
    let col := columns L q z
    let block := component col
    let term := termini L q s t
    let J := Idx block d
    let n := Fintype.card J
    ∃ (ob : (V × Fin 4) → Components col) (tb : Bool → Components col)
      (e : Fin n ≃ J) (j : Fin n → LocalRow ob block tb d),
      LocalColumns col ob block ∧
      (∀ t i, trace col (term t) i ≠ 0 → block i = tb t) ∧
      (∀ a, (∑ i : J, (entry col ob block term tb d (j a) i : ℝ) * z i.val.val) =
        (rhs ob block tb d (j a) : ℝ)) ∧
      let C : Matrix (Fin n) (Fin n) ℤ := fun a k => entry col ob block term tb d (j a) (e k)
      C.det ≠ 0 ∧ |(C.det : ℝ)| ≤ (n : ℝ) ^ ((n : ℝ)/2) ∧
        ∃ a : J → ℚ, ∀ i, (a i : ℝ) = z i.val.val ∧ (a i).den ∣ C.det.natAbs := by
  classical
  dsimp only
  letI : Fintype (Components (columns L q z)) :=
    Fintype.ofSurjective (component (columns L q z)) Quot.exists_rep
  obtain ⟨_,ob,tb,hl,htl,_⟩ := support_factorization L q hs ht hz.1
  have he := block_extreme_of_global (columns L q z) ob (component (columns L q z))
    (termini L q s t) tb d hl htl (positive_support_extreme L q hz)
  obtain ⟨e,j,hr,hm⟩ := local_active_minor (columns L q z) ob (component (columns L q z))
    (termini L q s t) tb d he
  exact ⟨ob,tb,e,j,hl,htl,hr,hm⟩

theorem literal_block_rank {z : Catalog L q → ℝ} (d : Components (columns L q z)) :
    let J := Idx (component (columns L q z)) d
    let c : J → (V × Fin 4) → F := fun i => columns L q z i
    Fintype.card J ≤ 2 ^ Module.finrank F (Submodule.span F (Set.range c)) - 1 := by
  classical
  dsimp only
  apply TIR3.Denominator.binary_rank_bound
  · intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact char_injective hij
  · intro i
    exact char_nonzero i.val.val.property.1

#print axioms meet_iff_intersection
#print axioms support_factorization
#print axioms proposition_10_3_denominator
#print axioms proposition_10_3_active_minor
#print axioms literal_block_rank
end
end TIR3.Support
