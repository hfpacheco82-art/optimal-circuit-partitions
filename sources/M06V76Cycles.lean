import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace M06V76

/-- The assembly identity, with the exact geometric deficit. -/
theorem square_deficit (s p t aX aZ aU : ℝ)
    (ha : aU = 6 - s - aX - aZ) :
    aU + (s - p - 2*t) = 6 - aX - aZ - p - 2*t := by linarith

theorem square_impossible (s p t aX aZ aU : ℝ)
    (ha : aU = 6 - s - aX - aZ) (hX : 0 < aX)
    (hZ : 0 ≤ aZ) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hU : 6 ≤ aU + (s - p - 2*t)) : False := by
  rw [square_deficit s p t aX aZ aU ha] at hU
  linarith

/-- Positive triple mass at a square would put each of four triple weights at most 1. -/
theorem square_no_triple (a b c d : ℝ) (hw : a+b+c+d=2)
    (h₁ : a+b+c≤1) (h₂ : b+c+d≤1) (h₃ : c+d+a≤1) (h₄ : d+a+b≤1) : False := by
  linarith

/-- A crossing between exclusive differences is impossible in the local budget calculation. -/
theorem exclusive_edges_zero (fu fi : ℝ) (e : ℕ)
    (hU : 6 ≤ fu) (hI : 4 < fi) (hs : 12 = fu + fi + 2*(e:ℝ)) : e = 0 := by
  by_contra hn
  have he : (1:ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
  linarith

section
variable {P E : Type*} [Fintype P]
variable (left right : E → P)

/-- The dual graph has an undirected adjacency for every primal edge. -/
def dualAdj (i j : P) : Prop :=
  ∃ e, (left e = i ∧ right e = j) ∨ (left e = j ∧ right e = i)

def sumFaces (f : P → ZMod 2) (e : E) : ZMod 2 := f (left e) + f (right e)

theorem constant_on_dual (connected :
    ∀ x y, Relation.ReflTransGen (dualAdj left right) x y)
    (f : P → ZMod 2) (hf : ∀ e, sumFaces left right f e = 0) :
    ∀ i j, f i = f j := by
  intro i j
  induction connected i j with
  | refl => rfl
  | @tail j k _ hstep ih =>
    obtain ⟨e, h | h⟩ := hstep
    · have hzero := hf e
      simp only [sumFaces, h.1, h.2] at hzero
      rw [ih]
      revert hzero
      generalize f j = a, f k = b
      revert a b
      decide
    · have hzero := hf e
      simp only [sumFaces, h.1, h.2] at hzero
      rw [ih]
      revert hzero
      generalize f j = a, f k = b
      revert a b
      decide

theorem sumFaces_pinned_injective (connected :
    ∀ x y, Relation.ReflTransGen (dualAdj left right) x y) (root : P) :
    Function.Injective (fun f : { f : P → ZMod 2 // f root = 0 } =>
      sumFaces left right f.val) := by
  intro f g h
  have hh : ∀ e, sumFaces left right (fun x => f.val x - g.val x) e = 0 := by
    intro e
    have he := congrFun h e
    dsimp [sumFaces] at *
    linear_combination he
  apply Subtype.ext
  funext i
  have hi := constant_on_dual left right connected _ hh i root
  simpa [f.property, g.property, sub_eq_zero] using hi

/-- A zero-boundary face chain has no nontrivial relation other than the all-face chain. -/
theorem face_relation_iff_constant (connected :
    ∀ x y, Relation.ReflTransGen (dualAdj left right) x y) (root : P)
    (f : P → ZMod 2) :
    (∀ e, sumFaces left right f e = 0) ↔ ∀ i, f i = f root := by
  refine ⟨fun h i => constant_on_dual left right connected f h i root, ?_⟩
  intro h e
  rw [sumFaces, h (left e), h (right e)]
  generalize f root = a
  revert a
  decide

end

theorem pentagon_counts_contradiction (n m F : ℕ)
    (hF : F = 18) (hE : 5*F = 2*m) (hcubic : 2*m = 3*n)
    (hdimension : F - 1 ≤ m - n + 1) : False := by omega

#print axioms square_deficit
#print axioms square_impossible
#print axioms square_no_triple
#print axioms exclusive_edges_zero
#print axioms constant_on_dual
#print axioms sumFaces_pinned_injective
#print axioms face_relation_iff_constant
#print axioms pentagon_counts_contradiction
end M06V76
