import M06V76Cycles
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators
namespace M06V76
abbrev F₂ := ZMod 2

theorem add_self₂ (a : F₂) : a+a=0 := by revert a; decide

section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (l r : E → V)

def edgeBoundary (e : E) : V → F₂ :=
  Pi.single (l e) 1 + Pi.single (r e) 1

def incidence : (E → F₂) →ₗ[F₂] (V → F₂) where
  toFun x := ∑ e, x e • edgeBoundary l r e
  map_add' x y := by
    change (∑ e, (x e + y e) • edgeBoundary l r e) = _
    simp_rw [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ e, (a*x e) • edgeBoundary l r e) = a • _
    rw [Finset.smul_sum]
    simp_rw [mul_smul]

theorem edgeBoundary_in_range (e : E) :
    edgeBoundary l r e ∈ LinearMap.range (incidence l r) := by
  classical
  refine ⟨Pi.single e 1, ?_⟩
  change (∑ i, Pi.single e 1 i • edgeBoundary l r i) = _
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem pair_in_range
    (con : ∀ i j, Relation.ReflTransGen (dualAdj l r) i j) (i j : V) :
    Pi.single i (1 : F₂) + Pi.single j 1 ∈ LinearMap.range (incidence l r) := by
  induction con i j with
  | refl =>
    have h : (Pi.single i (1:F₂) + Pi.single i 1 : V → F₂) = 0 := by
      funext v
      exact add_self₂ _
    rw [h]
    exact Submodule.zero_mem _
  | @tail j k _ hstep ih =>
    obtain ⟨e, he | he⟩ := hstep
    all_goals
      have hh := edgeBoundary_in_range l r e
      simp only [edgeBoundary, he.1, he.2] at hh
      have hs := Submodule.add_mem _ ih hh
      convert hs using 1
      funext v
      simp only [Pi.add_apply]
    · generalize ((Pi.single i (1:F₂) : V → F₂) v) = a, ((Pi.single j (1:F₂) : V → F₂) v) = b, ((Pi.single k (1:F₂) : V → F₂) v) = c
      revert a b c
      decide
    · generalize ((Pi.single i (1:F₂) : V → F₂) v) = a, ((Pi.single j (1:F₂) : V → F₂) v) = b, ((Pi.single k (1:F₂) : V → F₂) v) = c
      revert a b c
      decide

def pinned (root : V) (x : {i : V // i ≠ root} → F₂) (i : V) : F₂ :=
  if h : i ≠ root then x ⟨i,h⟩ else 0

def pairLift (root : V) :
    ({i : V // i ≠ root} → F₂) →ₗ[F₂] (V → F₂) where
  toFun x := fun i => if h : i ≠ root then x ⟨i,h⟩ else ∑ j, x j
  map_add' x y := by
    funext i
    by_cases h : i = root <;> simp [h, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    by_cases h : i = root <;> simp [h, Finset.mul_sum]

theorem pairLift_expansion (root : V) (x : {i : V // i ≠ root} → F₂) :
    pairLift root x = ∑ j : {i : V // i ≠ root},
      x j • (Pi.single j.val 1 + Pi.single root 1 : V → F₂) := by
  classical
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  change (if h : i ≠ root then x ⟨i,h⟩ else ∑ j, x j) = _
  by_cases h : i ≠ root
  · rw [dif_pos h, Finset.sum_eq_single ⟨i,h⟩]
    · simp [Pi.single_eq_of_ne h]
    · intro j _ hj
      have hj' : i ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hj']
    · simp
  · have hi : i = root := not_not.mp h
    subst i
    simp only [dif_neg (not_not_intro rfl), Pi.single_eq_same]
    exact Finset.sum_congr rfl fun j _ => by simp [Pi.single_eq_of_ne (Ne.symm j.property)]

theorem pairLift_injective (root : V) : Function.Injective (pairLift root) := by
  intro f g h
  funext i
  have hi := congrFun h i.val
  simpa [pairLift, i.property] using hi

theorem card_subtype_ne (root : V) : Fintype.card {i // i ≠ root} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  omega

/-- Upper bound on cycle dimension, derived from connectedness by explicit path boundaries. -/
theorem cycle_dimension_bound (root : V)
    (con : ∀ i j, Relation.ReflTransGen (dualAdj l r) i j) :
    Module.finrank F₂ (LinearMap.ker (incidence l r)) ≤ Fintype.card E - Fintype.card V + 1 := by
  let L : ({i : V // i ≠ root} → F₂) →ₗ[F₂] LinearMap.range (incidence l r) :=
    (pairLift root).codRestrict _ (fun x => by
      rw [pairLift_expansion]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (pair_in_range l r con j.val root)))
  have hi : Function.Injective L := fun f g h => pairLift_injective root (congrArg Subtype.val h)
  have hlo := L.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hlo
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlo
  have hh := LinearMap.finrank_range_add_finrank_ker (incidence l r)
  rw [Module.finrank_pi_fintype] at hh
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
  have hn := card_subtype_ne root
  change Fintype.card {i : V // i ≠ root} ≤ _ at hlo
  change Module.finrank F₂ (LinearMap.range (incidence l r)) +
    Module.finrank F₂ (LinearMap.ker (incidence l r)) = Fintype.card E at hh
  omega
end

section
variable {P E : Type*} [Fintype P] [DecidableEq P]
variable (l r : E → P)

def faceLinear : (P → F₂) →ₗ[F₂] (E → F₂) where
  toFun := sumFaces l r
  map_add' f g := by
    funext i
    change (f (l i) + g (l i)) + (f (r i) + g (r i)) = _
    simp only [Pi.add_apply, sumFaces]
    abel
  map_smul' a f := by
    funext i
    change a * f (l i) + a * f (r i) = a * (f (l i) + f (r i))
    rw [mul_add]

def pinnedLinear (root : P) : ({i : P // i ≠ root} → F₂) →ₗ[F₂] (P → F₂) where
  toFun := pinned root
  map_add' f g := by
    funext i
    by_cases hi : i ≠ root <;> simp [pinned, hi]
  map_smul' a f := by
    funext i
    by_cases hi : i ≠ root <;> simp [pinned, hi]

theorem face_rank_bound (root : P)
    (con : ∀ i j, Relation.ReflTransGen (dualAdj l r) i j)
    (K : Submodule F₂ (E → F₂)) [Module.Finite F₂ K]
    (hK : ∀ f, sumFaces l r f ∈ K) :
    Fintype.card P - 1 ≤ Module.finrank F₂ K := by
  let L : ({i : P // i ≠ root} → F₂) →ₗ[F₂] K :=
    ((faceLinear l r).comp (pinnedLinear root)).codRestrict K (fun f => hK (pinned root f))
  have hi : Function.Injective L := by
    intro f g h
    let pf : {f : P → F₂ // f root = 0} := ⟨pinned root f, by simp [pinned]⟩
    let pg : {f : P → F₂ // f root = 0} := ⟨pinned root g, by simp [pinned]⟩
    have hh : pf = pg := sumFaces_pinned_injective l r con root (congrArg Subtype.val h)
    funext i
    have hd := congrFun (congrArg Subtype.val hh) i.val
    simpa [pf, pg, pinned, i.property] using hd
  have hb := L.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hb
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hb
  change Fintype.card {i : P // i ≠ root} ≤ _ at hb
  have hn := card_subtype_ne root
  omega
end

/-- No cycle-only positive pentagon cover with the listed incidences, weights and connected dual. -/
theorem cycle_only_contradiction {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq V] [DecidableEq P] (v₀ : V) (p₀ : P)
    (src dst : E → V) (left right : E → P)
    (con : ∀ i j, Relation.ReflTransGen (dualAdj src dst) i j)
    (conDual : ∀ i j, Relation.ReflTransGen (dualAdj left right) i j)
    (evenFace : ∀ f, sumFaces left right f ∈ LinearMap.ker (incidence src dst))
    (hF : Fintype.card P = 18) (hE : 5 * Fintype.card P = 2 * Fintype.card E)
    (hcubic : 2 * Fintype.card E = 3 * Fintype.card V) : False := by
  apply pentagon_counts_contradiction _ _ _ hF hE hcubic
  exact (face_rank_bound left right p₀ conDual _ evenFace).trans (cycle_dimension_bound src dst v₀ con)

#print axioms edgeBoundary_in_range
#print axioms pair_in_range
#print axioms pairLift_expansion
#print axioms pairLift_injective
#print axioms cycle_dimension_bound
#print axioms face_rank_bound
#print axioms cycle_only_contradiction
end M06V76
