import TIR3BlockRows
import TIR3ComponentEquivalence
import TIR3ProductExtrema
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
namespace TIR3.Support
noncomputable section

variable {O I D K : Type*} [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype K] [Fintype D] [DecidableEq D]
variable (col : I → O → F) (ob : O → D) (block : I → D)
variable (term : K → O → F) (tb : K → D) (d : D)

def localSet : Set (Idx block d → ℝ) :=
  {z | BlockFeasible col ob block term tb d (extend block d z)}

def reindexLin {A B : Type*} (e : A ≃ B) : (A → ℝ) ≃ₗ[ℝ] (B → ℝ) where
  toFun f := f ∘ e.symm
  invFun f := f ∘ e
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem local_active_minor {z : Idx block d → ℝ}
    (hz : z ∈ (localSet col ob block term tb d).extremePoints ℝ) :
    let n := Fintype.card (Idx block d)
    ∃ (e : Fin n ≃ Idx block d) (j : Fin n → LocalRow ob block tb d),
      (∀ a, (∑ i : Idx block d, (entry col ob block term tb d (j a) i : ℝ) * z i) =
        (rhs ob block tb d (j a) : ℝ)) ∧
      let C : Matrix (Fin n) (Fin n) ℤ := fun a k => entry col ob block term tb d (j a) (e k)
      C.det ≠ 0 ∧ |(C.det : ℝ)| ≤ (n : ℝ) ^ ((n : ℝ)/2) ∧
        ∃ q : Idx block d → ℚ, ∀ i, (q i : ℝ) = z i ∧ (q i).den ∣ C.det.natAbs := by
  classical
  let n := Fintype.card (Idx block d)
  let e : Fin n ≃ Idx block d := (Fintype.equivFin _).symm
  let T := reindexLin e
  let A : Matrix (LocalRow ob block tb d) (Fin n) ℤ := fun j i => entry col ob block term tb d j (e i)
  let P := TIR3.Denominator.feasible (TIR3.Denominator.row A)
    (fun j => (rhs ob block tb d j : ℝ)) (isEq ob block tb d)
  have hP : T '' P = localSet col ob block term tb d := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (block_rows col ob block term tb d e v).1 hv
    · intro hw
      refine ⟨T.symm w, ?_, T.apply_symm_apply _⟩
      apply (block_rows col ob block term tb d e (T.symm w)).2
      change T (T.symm w) ∈ localSet col ob block term tb d
      rwa [T.apply_symm_apply]
  have ht : T.symm z ∈ P.extremePoints ℝ := by
    have H : z ∈ (T '' P).extremePoints ℝ := hP ▸ hz
    rw [← image_extremePoints T] at H
    obtain ⟨w,hw,he⟩ := H
    have he' : w = T.symm z := (T.eq_symm_apply).2 he
    exact he' ▸ hw
  obtain ⟨j,hj,hD,hbound,q,hq⟩ := TIR3.Denominator.vertex_active_minor A
      (rhs ob block tb d) (isEq ob block tb d) (fun j i => entry_binary col ob block term tb d j (e i)) ht
  have hrows (a : Fin n) :
      (∑ i : Idx block d, (entry col ob block term tb d (j a) i : ℝ) * z i) =
        (rhs ob block tb d (j a) : ℝ) := by
    rw [← e.sum_comp]
    exact hj a
  have hs : (Real.sqrt n)^n = (n : ℝ) ^ ((n : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    congr 1
    ring
  refine ⟨e,j,hrows,hD,by simpa only [hs] using hbound, q ∘ e.symm, fun i => ?_⟩
  simpa [T,reindexLin] using hq (e.symm i)

theorem local_denominators {z : Idx block d → ℝ}
    (hz : z ∈ (localSet col ob block term tb d).extremePoints ℝ) :
    ∃ D' : ℤ, D' ≠ 0 ∧ |(D' : ℝ)| ≤
        (Fintype.card (Idx block d) : ℝ) ^ ((Fintype.card (Idx block d) : ℝ)/2) ∧
      ∃ q : Idx block d → ℚ, ∀ i, (q i : ℝ) = z i ∧ (q i).den ∣ D'.natAbs := by
  obtain ⟨e,j,_,hj⟩ := local_active_minor col ob block term tb d hz
  let n := Fintype.card (Idx block d)
  let C : Matrix (Fin n) (Fin n) ℤ := fun a k => entry col ob block term tb d (j a) (e k)
  exact ⟨C.det,hj⟩

def splitLin : (I → ℝ) ≃ₗ[ℝ] ((d : D) → Idx block d → ℝ) where
  toEquiv := splitWeights block
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem block_extreme_of_global
    (hl : LocalColumns col ob block)
    (ht : ∀ t i, trace col (term t) i ≠ 0 → block i = tb t)
    {z : I → ℝ} (hz : z ∈ ({z | GlobalFeasible col term z} : Set (I → ℝ)).extremePoints ℝ) :
    (fun i : Idx block d => z i.val) ∈ (localSet col ob block term tb d).extremePoints ℝ := by
  classical
  let T := splitLin block
  let P : Set (I → ℝ) := {w | GlobalFeasible col term w}
  let Q : Set ((d : D) → Idx block d → ℝ) := Set.pi Set.univ (localSet col ob block term tb)
  have hPQ : T '' P = Q := by
    ext w
    simp only [Set.mem_image, Q, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (feasible_product col ob block term tb hl ht v).1 hv
    · intro hw
      refine ⟨T.symm w, ?_, T.apply_symm_apply _⟩
      apply (feasible_product col ob block term tb hl ht _).2
      intro b
      change T (T.symm w) b ∈ localSet col ob block term tb b
      simpa only [T.apply_symm_apply] using hw b
  have ht' : T z ∈ Q.extremePoints ℝ := by
    rw [← hPQ, ← image_extremePoints T]
    exact ⟨z,hz,rfl⟩
  rw [show Q = Set.pi Set.univ (localSet col ob block term tb) from rfl, extremePoints_pi] at ht'
  exact ht' d (Set.mem_univ _)

theorem block_extreme_and_denominators
    (hl : LocalColumns col ob block)
    (ht : ∀ t i, trace col (term t) i ≠ 0 → block i = tb t)
    {z : I → ℝ} (hz : z ∈ ({z | GlobalFeasible col term z} : Set (I → ℝ)).extremePoints ℝ) :
    ∃ D' : ℤ, D' ≠ 0 ∧ |(D' : ℝ)| ≤
        (Fintype.card (Idx block d) : ℝ) ^ ((Fintype.card (Idx block d) : ℝ)/2) ∧
      ∃ q : Idx block d → ℚ, ∀ i, (q i : ℝ) = z i ∧ (q i).den ∣ D'.natAbs := by
  exact local_denominators col ob block term tb d
    (block_extreme_of_global col ob block term tb d hl ht hz)

#print axioms local_active_minor
#print axioms block_extreme_of_global
#print axioms local_denominators
#print axioms block_extreme_and_denominators
end
end TIR3.Support
