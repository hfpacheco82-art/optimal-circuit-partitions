import TIR3ExplorationEdges

namespace TIR3.ExplorationBudget
open Finset SimpleGraph TIR3.ExplorationEdges
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Orient by the exploration order and count only earlier neighbours
beyond the first one. This proves the cycle-redundancy identity without
requiring an explicit spanning-tree data structure. -/
theorem redundancy_identity (key : V → ℕ) (hi : Function.Injective key) {r : V}
    (hr : ∀ v, v ≠ r → key r < key v)
    (hp : ∀ v, v ≠ r → ∃ u, G.Adj v u ∧ key u < key v) :
    (∑ v, ((earlier G key v).card - 1)) + (Fintype.card V - 1) =
      G.edgeFinset.card := by
  have hh (v : V) : ((earlier G key v).card - 1) + (if v = r then 0 else 1) =
      (earlier G key v).card := by
    by_cases h : v = r
    · subst v; simp [root_earlier_empty G key hr]
    · have hpos := earlier_card_pos G key hp h
      simp only [if_neg h]
      omega
  have hsum : (∑ v : V, if v = r then 0 else (1 : ℕ)) = Fintype.card V - 1 := by
    rw [← sum_erase_add _ _ (mem_univ r)]
    simp only [if_pos rfl, add_zero]
    rw [sum_congr rfl (fun x hx => if_neg (mem_erase.mp hx).1)]
    simp [card_erase_of_mem]
  calc
    _ = ∑ v : V, (((earlier G key v).card - 1) + (if v = r then 0 else 1)) := by
      rw [sum_add_distrib, hsum]
    _ = ∑ v, (earlier G key v).card := sum_congr rfl (fun v _ => hh v)
    _ = G.edgeFinset.card := earlier_sum_eq_edges G key hi

/-- All excess earlier neighbours are absorbed at degree-two vertices
other than the root, and at degree-three vertices with at least two
earlier neighbours. -/
theorem redundancy_budget (key : V → ℕ) {r : V}
    (hr : ∀ v, v ≠ r → key r < key v)
    (hdeg : ∀ v, G.degree v ≤ 3) :
    (∑ v, ((earlier G key v).card - 1)) ≤
      ((univ : Finset V).filter fun v => G.degree v = 2 ∧ v ≠ r).card +
      2 * ((univ : Finset V).filter fun v =>
        G.degree v = 3 ∧ 2 ≤ (earlier G key v).card).card := by
  let p := fun v : V => G.degree v = 2 ∧ v ≠ r
  let q := fun v : V => G.degree v = 3 ∧ 2 ≤ (earlier G key v).card
  change _ ≤ (univ.filter p).card + 2 * (univ.filter q).card
  have ht (v : V) : (earlier G key v).card - 1 ≤
      (if p v then 1 else 0) + (if q v then 2 else 0) := by
    have hcard := earlier_card_le_degree G key v
    have hmax := hdeg v
    by_cases h : v = r
    · subst v; simp [root_earlier_empty G key hr]
    · by_cases hp : p v <;> by_cases hq : q v
      all_goals simp only [hp, hq, if_true, if_false]
      all_goals simp [p, q, h] at hp hq
      all_goals omega
  calc
    _ ≤ ∑ v : V, ((if p v then 1 else 0) + (if q v then 2 else 0)) :=
      sum_le_sum (fun v _ => ht v)
    _ = _ := by
      rw [sum_add_distrib]
      have hp : (∑ v : V, if p v then (1 : ℕ) else 0) = (univ.filter p).card := by
        rw [← sum_filter]
        simp
      have hq : (∑ v : V, if q v then (2 : ℕ) else 0) = 2 * (univ.filter q).card := by
        rw [← sum_filter]
        simp [Nat.mul_comm]
      rw [hp, hq]

end TIR3.ExplorationBudget

#print axioms TIR3.ExplorationBudget.redundancy_identity
#print axioms TIR3.ExplorationBudget.redundancy_budget
