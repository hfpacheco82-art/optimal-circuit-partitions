import M04V63Local
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace M05.V72

/-- At each vertex, the three copies of interface mass have to agree with the
corresponding global edge variables. The local equations come from the actual
corner/centre point degrees, after removal of all nontight columns. -/
structure VertexFace where
  l : ℝ
  q : ℝ
  b : Fin 3 → ℝ
  d : Fin 3 → ℝ
  T : Fin 3 → ℝ
  l_le : l ≤ 1
  d_nonneg : ∀ i, 0 ≤ d i
  b_nonneg : ∀ i, 0 ≤ b i
  T_ge : ∀ i, 1 ≤ T i
  corner : ∀ i, b i + d i = 1 - l
  star : q - (∑ i, b i) + (∑ i, d i) = 1
  selector : ∀ i, T i = q - b i + d i

noncomputable def delta (v : VertexFace) : ℝ := (∑ i, v.d i) - (1 - v.l)
noncomputable def excess (v : VertexFace) (i : Fin 3) : ℝ := (v.T i - 1) / 2

theorem excess_nonneg (v : VertexFace) (i : Fin 3) : 0 ≤ excess v i := by
  unfold excess
  linarith [v.T_ge i]

theorem d_eq_delta_excess (v : VertexFace) (i : Fin 3) :
    v.d i = delta v + excess v i := by
  have hc := v.corner i
  have hs := v.star
  have ht := v.selector i
  have h0 := v.corner 0
  have h1 := v.corner 1
  have h2 := v.corner 2
  simp only [Fin.sum_univ_three] at hs
  unfold delta excess
  simp only [Fin.sum_univ_three]
  linarith

theorem l_eq (v : VertexFace) :
    v.l = 1 - 2*delta v - ∑ i, excess v i := by
  have h0 := d_eq_delta_excess v 0
  have h1 := d_eq_delta_excess v 1
  have h2 := d_eq_delta_excess v 2
  have hd : delta v = (∑ i, v.d i) - (1-v.l) := rfl
  simp only [Fin.sum_univ_three] at hd ⊢
  linarith

theorem q_eq (v : VertexFace) :
    v.q = 1 + ∑ i, excess v i := by
  have hc0 := v.corner 0
  have hc1 := v.corner 1
  have hc2 := v.corner 2
  have hd0 := d_eq_delta_excess v 0
  have hd1 := d_eq_delta_excess v 1
  have hd2 := d_eq_delta_excess v 2
  have hl := l_eq v
  have hs := v.star
  simp only [Fin.sum_univ_three] at hl hs ⊢
  linarith

theorem b_eq (v : VertexFace) (i : Fin 3) :
    v.b i = delta v + (∑ j, excess v j) - excess v i := by
  linarith [v.corner i,l_eq v,d_eq_delta_excess v i]

theorem b_ge_delta (v : VertexFace) (i : Fin 3) : delta v ≤ v.b i := by
  have h : excess v i ≤ ∑ j, excess v j :=
    Finset.single_le_sum (f := excess v) (fun j _ => excess_nonneg v j) (Finset.mem_univ i)
  linarith [b_eq v i]

theorem same_edge_delta (v w : VertexFace) (i j : Fin 3)
    (hd : v.d i = w.d j) (ht : v.T i = w.T j) : delta v = delta w := by
  have h : excess v i = excess w j := by simp [excess,ht]
  linarith [d_eq_delta_excess v i,d_eq_delta_excess w j]

theorem const_delta {V : Type*} (P : V → VertexFace) (a : V → V → Prop)
    (realized : ∀ u v, a u v → ∃ i j, (P u).d i = (P v).d j ∧ (P u).T i = (P v).T j)
    (connected : ∀ u v, Relation.EqvGen a u v) (u v : V) :
    delta (P u) = delta (P v) := by
  induction connected u v with
  | rel x y h =>
    obtain ⟨i,j,hd,ht⟩ := realized x y h
    exact same_edge_delta _ _ _ _ hd ht
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

theorem anchoring (v : VertexFace) (i j : Fin 3) (hne : i ≠ j)
    (hi : v.b i = 0) (hj : v.b j = 0) :
    delta v = 0 ∧ v.l = 1 ∧ ∀ k, v.d k = 0 ∧ v.b k = 0 ∧ excess v k = 0 := by
  have hz0 := d_eq_delta_excess v 0
  have hz1 := d_eq_delta_excess v 1
  have hz2 := d_eq_delta_excess v 2
  have he0 := excess_nonneg v 0
  have he1 := excess_nonneg v 1
  have he2 := excess_nonneg v 2
  have d0 := v.d_nonneg 0
  have d1 := v.d_nonneg 1
  have d2 := v.d_nonneg 2
  have hb0 := b_eq v 0
  have hb1 := b_eq v 1
  have hb2 := b_eq v 2
  have hl := l_eq v
  simp only [Fin.sum_univ_three] at hb0 hb1 hb2 hl
  have hn : v.l ≤ 1 := v.l_le
  have all : delta v = 0 ∧ excess v 0 = 0 ∧ excess v 1 = 0 ∧ excess v 2 = 0 := by
    fin_cases i <;> fin_cases j <;> (try contradiction) <;>
      (first | change v.b (0 : Fin 3) = 0 at hi | change v.b (1 : Fin 3) = 0 at hi | change v.b (2 : Fin 3) = 0 at hi) <;>
      (first | change v.b (0 : Fin 3) = 0 at hj | change v.b (1 : Fin 3) = 0 at hj | change v.b (2 : Fin 3) = 0 at hj) <;>
      constructor <;> (try (constructor <;> (try constructor))) <;> linarith
  obtain ⟨hd,h0,h1,h2⟩ := all
  refine ⟨hd,by linarith,?_⟩
  intro k
  have h (k : Fin 3) (hk : excess v k = 0) : v.d k = 0 ∧ v.b k = 0 ∧ excess v k = 0 := by
    refine ⟨?_,?_,hk⟩
    · linarith [d_eq_delta_excess v k]
    · linarith [v.corner k,d_eq_delta_excess v k]
  fin_cases k
  · exact h 0 h0
  · exact h 1 h1
  · exact h 2 h2

theorem interior_excess (v : VertexFace) (r : ℝ)
    (multipliers : ∀ i, (1/12-r/2) * (v.T i-1) = 0)
    (hr : r < 1/6) (i : Fin 3) : excess v i = 0 := by
  have hpos : (0 : ℝ) < 1/12-r/2 := by linarith
  have ht := (mul_eq_zero.mp (multipliers i)).resolve_left (ne_of_gt hpos)
  unfold excess
  linarith

theorem delta_nonneg_of_zero_excess (v : VertexFace) (i : Fin 3) (h : excess v i = 0) :
    0 ≤ delta v := by
  linarith [d_eq_delta_excess v i,v.d_nonneg i]

theorem single_anchor_of_nonneg (v : VertexFace) (i : Fin 3)
    (hδ : 0 ≤ delta v) (h : v.b i = 0) : delta v = 0 := by
  linarith [b_ge_delta v i]

theorem no_local_excess_if_no_crossing (v : VertexFace)
    (hδ : delta v = 0) (h : ∀ i, v.b i = 0) :
    v.l = 1 ∧ v.q = 1 ∧ ∀ i, v.d i = 0 ∧ v.T i = 1 := by
  obtain ⟨_,hl,hz⟩ := anchoring v 0 1 (by decide) (h 0) (h 1)
  have he : ∑ i, excess v i = 0 := by simp [(fun i => (hz i).2.2)]
  refine ⟨hl,by rw [q_eq,he,add_zero],fun i => ⟨(hz i).1,?_⟩⟩
  have hu := (hz i).2.2
  unfold excess at hu
  linarith

end M05.V72
