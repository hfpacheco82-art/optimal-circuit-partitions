import M06V73Optimal

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
namespace M06.V73
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

noncomputable def localPrice (r : V → ℝ) (v : V) : ℝ :=
  2 * r v + (∑ e ∈ ports G v, ∑ u ∈ (G.ends e).erase v, r u)

theorem port_sum_double_count (r : V → ℝ) :
    (∑ v, ∑ e ∈ ports G v, ∑ u ∈ (G.ends e).erase v, r u) =
    3 * ∑ v,r v := by
  let f (e : E) (v : V) := ∑ u ∈ (G.ends e).erase v, r u
  have hc (e : E) : (∑ v ∈ G.ends e, f e v) = ∑ v ∈ G.ends e, r v := by
    obtain ⟨a,b,hn,he⟩ := Finset.card_eq_two.mp (G.loopless e)
    have hna : a ∉ ({b} : Finset V) := by simpa
    have hnb : b ∉ ({a} : Finset V) := by simpa using hn.symm
    have hab : ({a,b} : Finset V) = {b,a} := by ext x; simp [or_comm]
    have ha : ({a,b} : Finset V).erase a = {b} := by rw [Finset.erase_insert hna]
    have hb : ({a,b} : Finset V).erase b = {a} := by rw [hab,Finset.erase_insert hnb]
    simp only [f,he,Finset.sum_insert hna,Finset.sum_singleton,ha,hb]
    ring
  change (∑ v, ∑ e ∈ ports G v, f e v) = _
  calc
    _ = ∑ v, ∑ e, if v ∈ G.ends e then f e v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      rfl
    _ = ∑ e, ∑ v ∈ G.ends e, f e v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter,Finset.filter_univ_mem]
    _ = ∑ e, ∑ v ∈ G.ends e, r v := Finset.sum_congr rfl fun e _ => hc e
    _ = ∑ e, ∑ v, if v ∈ G.ends e then r v else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter,Finset.filter_univ_mem]
    _ = ∑ v, ∑ e ∈ ports G v, r v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      exact (Finset.sum_filter ..).symm
    _ = _ := by
      have HP (v : V) : (ports G v).card = 3 := G.cubic v
      simp [Finset.sum_const,nsmul_eq_mul,HP,← Finset.mul_sum]

theorem local_price_sum (r : V → ℝ) : ∑ v, localPrice G r v = 5 * ∑ v, r v := by
  simp only [localPrice,Finset.sum_add_distrib,← Finset.mul_sum,port_sum_double_count]
  ring

theorem pointwise_bound_size_and_tight (r : V → ℝ)
    (htotal : ∑ v, r v = 1) (h : ∀ v, localPrice G r v ≤ 1 / 2) :
    10 ≤ Fintype.card V ∧ (Fintype.card V = 10 → ∀ v, localPrice G r v = 1 / 2) := by
  have hs := local_price_sum G r
  rw [htotal,mul_one] at hs
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)
  simp [Finset.sum_const,nsmul_eq_mul,hs] at hh
  refine ⟨by exact_mod_cast (show (10 : ℝ) ≤ Fintype.card V by linarith),?_⟩
  intro hn v
  apply le_antisymm (h v)
  by_contra! hlt
  have hlt' := Finset.sum_lt_sum (s := Finset.univ) (fun u _ => h u) ⟨v,Finset.mem_univ _,hlt⟩
  simp [Finset.sum_const,nsmul_eq_mul,hs,hn] at hlt'
  norm_num at hlt'

#print axioms M06.V73.pointwise_bound_size_and_tight
end M06.V73
