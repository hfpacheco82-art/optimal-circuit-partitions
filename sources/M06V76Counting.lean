import M06V76Dual

open scoped BigOperators
namespace M06V76

section
variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
  [DecidableEq V] [DecidableEq E] [DecidableEq P]
variable (src dst : E → V) (left right : E → P)

def faceAt (v : V) : Finset P :=
  Finset.univ.filter fun p => (atFaceVertex src dst left right v p).Nonempty

theorem sum_filter_swap {X Y R : Type*} [Fintype X] [Fintype Y] [AddCommMonoid R]
    (B : X → Y → Prop) [DecidableRel B] (f : X → Y → R) :
    (∑ x, ∑ y ∈ Finset.univ.filter (B x), f x y) =
      ∑ y, ∑ x ∈ Finset.univ.filter (fun x => B x y), f x y := by
  simp only [Finset.sum_filter]
  exact Finset.sum_comm

theorem card_faces_at (v : V)
    (cubic : (atVertex src dst v).card = 3)
    (distinct : ∀ e, left e ≠ right e)
    (two : ∀ p, (atFaceVertex src dst left right v p).Nonempty →
      (atFaceVertex src dst left right v p).card = 2) :
    (faceAt src dst left right v).card = 3 := by
  have count : (∑ p : P, (atFaceVertex src dst left right v p).card) =
      2 * (atVertex src dst v).card := by
    have eqFilter (p : P) : atFaceVertex src dst left right v p =
        Finset.univ.filter (fun e => e ∈ atVertex src dst v ∧
          (left e = p ∨ right e = p)) := by ext e; simp [atFaceVertex,inFace]
    simp_rw [eqFilter, Finset.card_eq_sum_ones]
    rw [sum_filter_swap]
    have row (e : E) :
        (Finset.univ.filter (fun p => e ∈ atVertex src dst v ∧
          (left e = p ∨ right e = p))).card =
          if e ∈ atVertex src dst v then 2 else 0 := by
      by_cases he : e ∈ atVertex src dst v
      · have hset : Finset.univ.filter (fun p => e ∈ atVertex src dst v ∧
          (left e = p ∨ right e = p)) = {left e,right e} := by
          ext p
          simp [he, eq_comm]
        rw [hset]; simp [he, distinct e]
      · simp [he]
    simp_rw [← Finset.card_eq_sum_ones, row, ← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
  have rewrite : (∑ p : P, (atFaceVertex src dst left right v p).card) =
      2 * (faceAt src dst left right v).card := by
    have hh (p : P) : (atFaceVertex src dst left right v p).card =
        if (atFaceVertex src dst left right v p).Nonempty then 2 else 0 := by
      by_cases h : (atFaceVertex src dst left right v p).Nonempty
      · simp [h, two p h]
      · have hz := Finset.not_nonempty_iff_eq_empty.mp h
        simp [h,hz]
    simp_rw [hh, ← Finset.sum_filter]
    simp [faceAt, Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
  omega

theorem pentagon_card (a : V → ℝ)
    (hWeight : ∀ p, (∑ v ∈ Finset.univ.filter
      (fun v => (atFaceVertex src dst left right v p).Nonempty), a v) = 1)
    (hTotal : ∑ v, a v = 6)
    (hLocal : ∀ v, (faceAt src dst left right v).card = 3) : Fintype.card P = 18 := by
  have hh : (∑ p : P, ∑ v ∈ Finset.univ.filter
      (fun v => (atFaceVertex src dst left right v p).Nonempty), a v) =
      ∑ v, 3 * a v := by
    rw [sum_filter_swap]
    apply Finset.sum_congr rfl
    intro v _
    change (∑ _p ∈ faceAt src dst left right v, a v) = _
    simp [Finset.sum_const, hLocal v, nsmul_eq_mul]
  simp_rw [hWeight] at hh
  rw [← Finset.mul_sum, hTotal] at hh
  simp at hh
  exact_mod_cast (show (Fintype.card P : ℝ) = 18 by linarith)

theorem pentagon_edge_count
    (distinct : ∀ e, left e ≠ right e)
    (five : ∀ p, (inFace left right p).card = 5) :
    5 * Fintype.card P = 2 * Fintype.card E := by
  have hh : (∑ p : P, ∑ _e ∈ inFace left right p, (1:ℕ)) =
      ∑ _e : E, (2:ℕ) := by
    unfold inFace
    rw [sum_filter_swap]
    apply Finset.sum_congr rfl
    intro e _
    have hset : Finset.univ.filter (fun p => left e = p ∨ right e = p) =
        {left e,right e} := by
      ext p
      simp [eq_comm]
    rw [hset, ← Finset.card_eq_sum_ones]
    simp [distinct e]
  simp_rw [← Finset.card_eq_sum_ones, five] at hh
  simpa [nsmul_eq_mul, Nat.mul_comm] using hh

theorem cubic_edge_count
    (distinct : ∀ e, src e ≠ dst e)
    (cub : ∀ v, (atVertex src dst v).card = 3) :
    2 * Fintype.card E = 3 * Fintype.card V := by
  exact (by
    have hh : (∑ v : V, ∑ _e ∈ atVertex src dst v, (1:ℕ)) =
        ∑ _e : E, (2:ℕ) := by
      unfold atVertex
      rw [sum_filter_swap]
      apply Finset.sum_congr rfl
      intro e _
      have hset : Finset.univ.filter (fun v => src e = v ∨ dst e = v) =
          {src e,dst e} := by
        ext p
        simp [eq_comm]
      rw [hset, ← Finset.card_eq_sum_ones]
      simp [distinct e]
    simp_rw [← Finset.card_eq_sum_ones, cub] at hh
    simpa [nsmul_eq_mul,Nat.mul_comm] using hh.symm)

/-- Face boundaries are even at each vertex, hence so is their binary sum. -/
theorem sumFaces_even (srcNe : ∀ e, src e ≠ dst e)
    (faceNe : ∀ e, left e ≠ right e)
    (two : ∀ v p, (atFaceVertex src dst left right v p).Nonempty →
      (atFaceVertex src dst left right v p).card = 2)
    (f : P → F₂) :
    sumFaces left right f ∈ LinearMap.ker (incidence src dst) := by
  rw [LinearMap.mem_ker]
  funext v
  change (∑ e, sumFaces left right f e • edgeBoundary src dst e) v = 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hev (e : E) : edgeBoundary src dst e v =
      if e ∈ atVertex src dst v then 1 else 0 := by
    have hh := srcNe e
    by_cases h₁ : v = src e
    · have h₂ : v ≠ dst e := fun h₂ => hh (h₁.symm.trans h₂)
      simp [edgeBoundary, atVertex, h₁, Pi.single_eq_of_ne hh]
    · by_cases h₂ : v = dst e
      · simp [edgeBoundary, atVertex, h₂, Pi.single_eq_of_ne hh.symm]
      · simp [edgeBoundary, atVertex, h₁, h₂, Pi.single_eq_of_ne, eq_comm]
  have hface (e : E) : sumFaces left right f e =
      ∑ p ∈ Finset.univ.filter (fun p => left e = p ∨ right e = p), f p := by
    have hset : Finset.univ.filter (fun p => left e = p ∨ right e = p) =
        {left e,right e} := by ext p; simp [eq_comm]
    rw [hset,Finset.sum_insert (by simpa using faceNe e)]
    simp [sumFaces]
  simp_rw [hev, hface, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have eqFilt : Finset.univ.filter (fun e => e ∈ atVertex src dst v) = atVertex src dst v := by ext e; simp
  rw [eqFilt]
  change (∑ e ∈ atVertex src dst v, ∑ p ∈ Finset.univ.filter
    (fun p => left e = p ∨ right e = p), f p) = 0
  have turn :
      (∑ e ∈ atVertex src dst v, ∑ p ∈ Finset.univ.filter
        (fun p => left e = p ∨ right e = p), f p) =
      ∑ p : P, ∑ _e ∈ atFaceVertex src dst left right v p, f p := by
    simp only [atFaceVertex, inFace, Finset.inter_filter, Finset.inter_univ]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [turn]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hh : (atFaceVertex src dst left right v p).Nonempty
  · rw [Finset.sum_const,two v p hh,two_nsmul,add_self₂]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hh]

/-- Binary dimension contradiction starting from direct local pentagon-cover data. -/
theorem pentagon_cover_impossible (v₀ : V) (p₀ : P)
    (con : ∀ i j, Relation.ReflTransGen (dualAdj src dst) i j)
    (srcNe : ∀ e, src e ≠ dst e) (faceNe : ∀ e, left e ≠ right e)
    (cubic : ∀ v, (atVertex src dst v).card = 3)
    (two : ∀ v p, (atFaceVertex src dst left right v p).Nonempty →
      (atFaceVertex src dst left right v p).card = 2)
    (five : ∀ p, (inFace left right p).card = 5)
    (a : V → ℝ)
    (hWeight : ∀ p, (∑ v ∈ Finset.univ.filter
      (fun v => (atFaceVertex src dst left right v p).Nonempty), a v) = 1)
    (hTotal : ∑ v, a v = 6) : False := by
  have he (p : P) : (inFace left right p).Nonempty :=
    Finset.card_pos.mp (by rw [five]; decide)
  exact cycle_only_contradiction v₀ p₀ src dst left right con
    (dual_connected src dst left right con cubic two he)
    (sumFaces_even src dst left right srcNe faceNe two)
    (pentagon_card src dst left right a hWeight hTotal
      (fun v => card_faces_at src dst left right v (cubic v) faceNe (two v)))
    (pentagon_edge_count left right faceNe five)
    (cubic_edge_count src dst srcNe cubic)

end

#print axioms sum_filter_swap
#print axioms card_faces_at
#print axioms pentagon_card
#print axioms pentagon_edge_count
#print axioms cubic_edge_count
#print axioms sumFaces_even
#print axioms pentagon_cover_impossible
end M06V76
