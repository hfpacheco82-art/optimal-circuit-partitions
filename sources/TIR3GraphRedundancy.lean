import TIR3ExplorationBudget
import TIR3PaletteRedundancy

namespace TIR3.GraphRedundancy
open Finset SimpleGraph TIR3.RootedExploration TIR3.ExplorationEdges
open TIR3.ExplorationBudget TIR3.PaletteRedundancy
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def degreeCount (i : ℕ) : ℕ :=
  ((univ : Finset V).filter fun v => G.degree v = i).card

def multipleEarlier (key : V → ℕ) : ℕ :=
  ((univ : Finset V).filter fun v =>
    G.degree v = 3 ∧ 2 ≤ (earlier G key v).card).card

private theorem sum_indicator (p : V → Prop) [DecidablePred p] (m : ℕ) :
    (∑ v : V, if p v then m else 0) = m * ((univ : Finset V).filter p).card := by
  rw [← sum_filter]
  simp [Nat.mul_comm]

theorem class_card_sum (lo : ∀ v, 1 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 3) :
    Fintype.card V = degreeCount G 1 + degreeCount G 2 + degreeCount G 3 := by
  have hh (v : V) :
      1 = ((if G.degree v = 1 then 1 else 0) + (if G.degree v = 2 then 1 else 0) +
        (if G.degree v = 3 then 1 else 0) : ℕ) := by
    have := lo v
    have := hi v
    interval_cases G.degree v <;> simp
  have hs := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => hh v)
  simpa only [sum_add_distrib, sum_indicator, one_mul, sum_const, smul_eq_mul, mul_one,
    card_univ, degreeCount] using hs

theorem class_degree_sum (lo : ∀ v, 1 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 3) :
    ∑ v, G.degree v = degreeCount G 1 + 2 * degreeCount G 2 + 3 * degreeCount G 3 := by
  have hh (v : V) :
      G.degree v = ((if G.degree v = 1 then 1 else 0) + (if G.degree v = 2 then 2 else 0) +
        (if G.degree v = 3 then 3 else 0) : ℕ) := by
    have := lo v
    have := hi v
    interval_cases G.degree v <;> simp
  have hs := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => hh v)
  simpa only [sum_add_distrib, sum_indicator, one_mul, degreeCount] using hs

/-- All purely graph-theoretic hypotheses for the large-component part
of Lemma 8.1. The input is a connected, noncubic, subcubic simple graph of
order at least three. No redundancy or ordering bound is assumed. -/
theorem graph_exploration_lower_bound (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) (hi : ∀ v, G.degree v ≤ 3)
    (hnc : ∃ v, G.degree v ≤ 2) :
    ∃ r : V, ∃ key : V → ℕ, Function.Injective key ∧ G.degree r ≤ 2 ∧
      (∀ v, v ≠ r → key r < key v) ∧
      (∀ v, v ≠ r → ∃ u, G.Adj v u ∧ key u < key v) ∧
      3 ≤ degreeCount G 1 + degreeCount G 2 + multipleEarlier G key := by
  classical
  have lo (v : V) : 1 ≤ G.degree v := by
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨u, hu, _⟩ := adjacent_predecessor G hc (Ne.symm hw)
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt ((G.degree_pos_iff_exists_adj v).mpr ⟨u, hu⟩))
  obtain ⟨r, hrdeg, hprefer⟩ :
      ∃ r : V, G.degree r ≤ 2 ∧ ((∃ v, G.degree v = 2) → G.degree r = 2) := by
    by_cases h : ∃ v, G.degree v = 2
    · obtain ⟨v,hv⟩ := h; exact ⟨v, by omega, fun _ => hv⟩
    · obtain ⟨v,hv⟩ := hnc; exact ⟨v, hv, fun hn' => (h hn').elim⟩
  obtain ⟨key, hkey, hr, hp⟩ := exists_rooted_exploration G hc r
  refine ⟨r, key, hkey, hrdeg, hr, hp, ?_⟩
  let d₁ := degreeCount G 1
  let d₂ := degreeCount G 2
  let t := degreeCount G 3
  let h := multipleEarlier G key
  let β := ∑ v, ((earlier G key v).card - 1)
  change 3 ≤ d₁ + d₂ + h
  have hc' : Fintype.card V = d₁ + d₂ + t := class_card_sum G lo hi
  have hdeg : ∑ v, G.degree v = d₁ + 2 * d₂ + 3 * t := class_degree_sum G lo hi
  have hβ : β + (Fintype.card V - 1) = G.edgeFinset.card :=
    redundancy_identity G key hkey hr hp
  have hds := G.sum_degrees_eq_twice_card_edges
  have hg : 2 * β + d₁ = 2 + t := by omega
  have hlow : 1 ≤ d₁ + d₂ := by
    have hl := lo r
    have hb (i : ℕ) (hv : G.degree r = i) : 1 ≤ degreeCount G i :=
      card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
    rcases (show G.degree r = 1 ∨ G.degree r = 2 by omega) with ha | ha
    · have h1 : 1 ≤ d₁ := hb 1 ha; omega
    · have h2 : 1 ≤ d₂ := hb 2 ha; omega
  have hbudget := redundancy_budget G key hr hi
  have hd₂ :
      ((univ : Finset V).filter fun v => G.degree v = 2 ∧ v ≠ r).card = d₂ - 1 := by
    by_cases he : ∃ v, G.degree v = 2
    · have heq : ((univ : Finset V).filter fun v => G.degree v = 2 ∧ v ≠ r) =
          ((univ : Finset V).filter fun v => G.degree v = 2).erase r := by
        ext v; simp [and_comm]
      rw [heq, card_erase_of_mem (by simp [hprefer he])]
      rfl
    · push_neg at he
      simp [he, d₂, degreeCount]
  have hcap : β ≤ 2 * h + (d₂ - 1) := by rw [hd₂] at hbudget; simpa only [β, h, multipleEarlier, Nat.add_comm] using hbudget
  apply redundancy_lower_bound t d₁ d₂ h β hlow hg ?_ ?_ ?_ hcap
  · intro ht
    obtain ⟨v,hv⟩ := card_pos.mp ht
    have hd := (mem_filter.mp hv).2
    have hlt := G.degree_lt_card_verts v
    omega
  · intro h1 h2 ht
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < d₁ by omega)
    have hd := (mem_filter.mp hv).2
    have h4 : Fintype.card V = 4 := by omega
    have ht' : t ≤ 1 := four_vertices_leaf_degree_three G v h4 hd
    omega
  · omega

end TIR3.GraphRedundancy

#print axioms TIR3.GraphRedundancy.graph_exploration_lower_bound
