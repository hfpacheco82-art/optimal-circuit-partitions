import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace TIR3.Support

noncomputable section

abbrev F := ZMod 2

section Projection

variable {V D I : Type*} [AddCommGroup V] [Module F V] [DecidableEq D]
variable (U : D → Submodule F V) (col : I → V) (block : I → D)

/-- Project evaluations to one block of independent column spans. The resulting
evaluations come from one linear functional on the whole ambient space. -/
theorem project_evaluations (indep : iSupIndep U)
    (contained : ∀ i, col i ∈ U (block i)) (f : V →ₗ[F] F) (b : D) :
    ∃ g : V →ₗ[F] F, ∀ i, g (col i) = if block i = b then f (col i) else 0 := by
  let p := U b
  let q := ⨆ j, ⨆ (_ : j ≠ b), U j
  have pq : Disjoint p q := (iSupIndep_def.mp indep) b
  obtain ⟨r, hr⟩ := Submodule.exists_isCompl (p ⊔ q)
  have hqr : (q ⊔ r) ⊓ (p ⊔ q) = q := by
    rw [sup_inf_assoc_of_le r (show q ≤ p ⊔ q from le_sup_right)]
    have hd : r ⊓ (p ⊔ q) = ⊥ := hr.disjoint.symm.eq_bot
    rw [hd, sup_bot_eq]
  have hc : IsCompl p (q ⊔ r) := by
    constructor
    · rw [disjoint_iff_inf_le]
      have hsub : p ⊓ (q ⊔ r) ≤ q := by
        calc
          p ⊓ (q ⊔ r) ≤ (p ⊔ q) ⊓ (q ⊔ r) := inf_le_inf_right _ le_sup_left
          _ = q := by rw [inf_comm]; exact hqr
      exact (le_inf inf_le_left hsub).trans pq.le_bot
    · rw [codisjoint_iff_le_sup, ← sup_assoc, hr.sup_eq_top]
  refine ⟨(f.comp p.subtype).comp (p.linearProjOfIsCompl (q ⊔ r) hc), ?_⟩
  intro i
  by_cases hi : block i = b
  · have hp : col i ∈ p := by simpa [p, hi] using contained i
    let x : p := ⟨col i, hp⟩
    change f ↑(p.linearProjOfIsCompl (q ⊔ r) hc x) = _
    rw [Submodule.linearProjOfIsCompl_apply_left, if_pos hi]
  · have subspace : U (block i) ≤ q :=
      (le_iSup (fun _ : block i ≠ b => U (block i)) hi).trans
        (le_iSup (fun j => ⨆ (_ : j ≠ b), U j) (block i))
    have hq : col i ∈ q := subspace (contained i)
    have hqr' : col i ∈ q ⊔ r := (show q ≤ q ⊔ r from le_sup_left) hq
    change f ↑(p.linearProjOfIsCompl (q ⊔ r) hc (col i)) = _
    rw [Submodule.linearProjOfIsCompl_apply_right' hc (col i) hqr', if_neg hi]
    simp

end Projection

section Weight

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
variable (z : I → ℝ) (block : I → D)

def project (b : D) (y : I → F) : I → F := fun i => if block i = b then y i else 0

def cost (y : I → F) : ℝ := ∑ i, if y i = 1 then z i else 0

theorem cost_nonneg (hz : ∀ i, 0 ≤ z i) (y : I → F) : 0 ≤ cost z y := by
  unfold cost
  exact sum_nonneg fun i _ => by split_ifs <;> simp [hz]

theorem positive_cost (hz : ∀ i, 0 < z i) {y : I → F} {i : I} (hi : y i ≠ 0) :
    0 < cost z y := by
  have hi' : y i = 1 := by revert hi; generalize y i = c; fin_cases c <;> simp
  unfold cost
  have h := Finset.single_le_sum (f := fun j : I => if y j = 1 then z j else 0)
    (fun j _ => by
      change 0 ≤ (if y j = 1 then z j else 0)
      split_ifs <;> simp [(hz j).le]) (Finset.mem_univ i)
  exact lt_of_lt_of_le (hz i) (by simpa [hi'] using h)

theorem sum_projects (y : I → F) : (∑ b : D, project block b y) = y := by
  ext i
  simp [project,Finset.sum_ite_eq']

theorem sum_cost_projects (y : I → F) : (∑ b : D, cost z (project block b y)) = cost z y := by
  unfold cost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have E (b : D) : (if project block b y i = 1 then z i else 0) =
      if block i = b then (if y i = 1 then z i else 0) else 0 := by
    by_cases h : block i = b <;> simp [project,h]
  simp_rw [E]
  simp

/-- The projections must be realized globally, i.e. must belong to Y.
Then any odd response of total cost exactly one lies in a single block. -/
theorem odd_unit_localizes (Y : Submodule F (I → F)) (ell : Y →ₗ[F] F)
    (hy : ∀ b y, y ∈ Y → project block b y ∈ Y)
    (hodd : ∀ y : Y, ell y = 1 → 1 ≤ cost z y)
    (hz : ∀ i, 0 < z i) (y : Y) (ho : ell y = 1) (hc : cost z y = 1) :
    ∃ b : D, ∀ i, y.val i ≠ 0 → block i = b := by
  classical
  let ys (b : D) : Y := ⟨project block b y, hy b y y.property⟩
  have hs : (∑ b, ys b) = y := by
    apply Subtype.ext
    simpa [ys] using sum_projects block y.val
  have hl : (∑ b, ell (ys b)) = 1 := by rw [← map_sum, hs, ho]
  have witness : ∃ b, ell (ys b) = 1 := by
    by_contra hn
    have hz' (b : D) : ell (ys b) = 0 := by
      obtain h | h : ell (ys b) = 0 ∨ ell (ys b) = 1 := by
        generalize ell (ys b) = c
        fin_cases c <;> simp
      · exact h
      · exact False.elim (hn ⟨b,h⟩)
    simp [hz'] at hl
  obtain ⟨b, hb⟩ := witness
  have hb' : 1 ≤ cost z (project block b y) := hodd (ys b) hb
  refine ⟨b, fun i hni => ?_⟩
  by_contra hdiff
  have hpos : 0 < cost z (project block (block i) y) := by
    apply positive_cost z hz (i := i)
    simpa [project] using hni
  have htotal := sum_cost_projects z block y.val
  rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at htotal
  have hrest : cost z (project block (block i) y) ≤
      ∑ a ∈ Finset.univ.erase b, cost z (project block a y) :=
    Finset.single_le_sum (f := fun a => cost z (project block a y)) (fun a _ => cost_nonneg z (fun j => (hz j).le) _) (Finset.mem_erase.mpr ⟨hdiff, Finset.mem_univ _⟩)
  linarith

end Weight

#print axioms project_evaluations
#print axioms odd_unit_localizes

end
end TIR3.Support
