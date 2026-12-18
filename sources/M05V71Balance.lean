import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace M05.V71

variable {V E I : Type*} [DecidableEq V] [Fintype I]

def covering (S : I → Finset V) (x : I → ℝ) (v : V) : ℝ :=
  ∑ j, if v ∈ S j then x j else 0

def crossing (S : I → Finset V) (x : I → ℝ) (v w : V) : ℝ :=
  ∑ j, if v ∈ S j ∧ w ∉ S j then x j else 0

def internalMass (S : I → Finset V) (x : I → ℝ) (v w : V) : ℝ :=
  ∑ j, if v ∈ S j ∧ w ∈ S j then x j else 0

theorem cover_split (S : I → Finset V) (x : I → ℝ) (v w : V) :
    covering S x v = crossing S x v w + internalMass S x v w := by
  unfold covering crossing internalMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hv : v ∈ S j <;> by_cases hw : w ∈ S j <;> simp [hv,hw]

theorem internalMass_comm (S : I → Finset V) (x : I → ℝ) (v w : V) :
    internalMass S x v w = internalMass S x w v := by
  simp [internalMass, and_comm]

theorem crossing_symmetric_of_cover (S : I → Finset V) (x : I → ℝ) (v w : V)
    (h : covering S x v = covering S x w) :
    crossing S x v w = crossing S x w v := by
  rw [cover_split S x v w, cover_split S x w v, internalMass_comm S x v w] at h
  linarith

variable (left right : E → V)

def Neighbor (v w : V) : Prop := ∃ e, left e = v ∧ right e = w

theorem constant_of_edges (l : V → ℝ)
    (hlocal : ∀ e, l (left e) = l (right e))
    (hconn : ∀ v w, Relation.EqvGen (Neighbor left right) v w) : ∀ v w, l v = l w := by
  intro v w
  have p := hconn v w
  induction p with
  | rel v w h => obtain ⟨e, rfl, rfl⟩ := h; exact hlocal e
  | refl v => rfl
  | symm v w _ ih => exact ih.symm
  | trans v w u _ _ h₁ h₂ => exact h₁.trans h₂

/-- Global constancy comes from the Q equations and connectedness,
    without assuming a common transversal mass as an input. -/
theorem delta_normal_form (l : V → ℝ) (d : E → ℝ) (e0 : E)
    (hnl : ∀ v, 0 ≤ l v) (hnd : ∀ e, 0 ≤ d e)
    (qL : ∀ e, l (left e) + 2 * d e = 1)
    (qR : ∀ e, l (right e) + 2 * d e = 1)
    (conn : ∀ v w, Relation.EqvGen (Neighbor left right) v w) :
    ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / 2 ∧
      (∀ e, d e = δ) ∧ (∀ v, l v = 1 - 2 * δ) := by
  have hl := constant_of_edges left right l (fun e => by linarith [qL e,qR e]) conn
  refine ⟨d e0,hnd e0, by linarith [hnl (left e0),qL e0], ?_, ?_⟩
  · intro e; linarith [hl (left e) (left e0),qL e,qL e0]
  · intro v; linarith [hl v (left e0),qL e0]

/-- An uncrossed edge and nonnegative support masses eliminate all proper columns. -/
theorem uncut_forces_rigidity [DecidableEq I] (S : I → Finset V) (x : I → ℝ) (iTop : I)
    (l : V → ℝ) (δ : ℝ) (e0 : E)
    (nonneg : ∀ j, 0 ≤ x j)
    (cover : ∀ v, covering S x v = 1)
    (bdry : ∀ e, crossing S x (left e) (right e) = δ ∧
      crossing S x (right e) (left e) = δ)
    (huncut : ∀ j, left e0 ∈ S j → right e0 ∈ S j)
    (proper : ∀ j ≠ iTop, ∃ e, (left e ∈ S j ∧ right e ∉ S j) ∨
      (right e ∈ S j ∧ left e ∉ S j))
    (corner : ∀ v, l v = 1 - 2 * δ)
    (top : ∀ v, v ∈ S iTop) :
    δ = 0 ∧ (∀ j ≠ iTop, x j = 0) ∧ x iTop = 1 ∧ ∀ v, l v = 1 := by
  have hz : δ = 0 := by
    rw [← (bdry e0).1]
    unfold crossing
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (fun h => h.2 (huncut j h.1))
  have vanish (j : I) (hj : j ≠ iTop) : x j = 0 := by
    obtain ⟨e,he⟩ := proper j hj
    have test (v w : V) (h : v ∈ S j ∧ w ∉ S j)
        (hh : crossing S x v w = δ) : x j = 0 := by
      have hnon (i : I) : 0 ≤ (if v ∈ S i ∧ w ∉ S i then x i else 0) := by
        split <;> simp_all [nonneg]
      have hle := Finset.single_le_sum (f := fun i =>
        if v ∈ S i ∧ w ∉ S i then x i else 0) (fun i _ => hnon i) (Finset.mem_univ j)
      dsimp only at hle
      rw [if_pos h] at hle
      change x j ≤ crossing S x v w at hle
      rw [hh,hz] at hle
      exact le_antisymm hle (nonneg j)
    exact he.elim (fun h => test _ _ h (bdry e).1) (fun h => test _ _ h (bdry e).2)
  refine ⟨hz,vanish,?_,fun v => by rw [corner v,hz]; ring⟩
  have hv := cover (left e0)
  unfold covering at hv
  rw [Finset.sum_eq_single iTop] at hv
  · simpa [top] using hv
  · intro j _ hj
    rw [vanish j hj]; simp
  · simp

/-- Recover two matching half-edge masses from the actual cover split. -/
theorem half_mass_recombine (S : I → Finset V) (x : I → ℝ)
    (p a b : E → ℝ) (hCov : ∀ v, covering S x v = 1)
    (hL : ∀ e, p e + a e = crossing S x (left e) (right e))
    (hR : ∀ e, p e + b e = crossing S x (right e) (left e)) :
    ∀ e, a e = b e := by
  intro e
  have hh := crossing_symmetric_of_cover S x (left e) (right e) (by simp [hCov])
  linarith [hL e,hR e]

end M05.V71
