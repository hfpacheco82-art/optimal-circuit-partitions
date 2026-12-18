import M07V80Main
import M07V80RigidityCorollary
import M07V80OrderCuts

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M06.V77
namespace TIR2.V81.Triangle
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

theorem cover_scaled (F : Finset (Finset V)) (m : Finset V → ℝ) (c : ℝ) (v : V) :
    cover F (fun S => m S / c) v = cover F m v / c := by
  unfold cover
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S h
  split <;> simp

theorem outgoing_scaled (F : Finset (Finset V)) (m : Finset V → ℝ) (c : ℝ) (v : V) (e : E) :
    outgoing G F (fun S => m S / c) v e = outgoing G F m v e / c := by
  unfold outgoing
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S h
  split <;> simp

/-- After projection of the literal equations out of the triangle
expansion, there is no nonzero boundary mass: otherwise divide by
the common positive exit and apply the v80 geometric obstruction. -/
theorem triangle_projected_rigidity [Nonempty V] (r : V → ℝ)
    (ht : ∑ v,r v = 1) (h3 : TIR2.V80.Cut3 G)
    (F : Finset (Finset V)) (m : Finset V → ℝ)
    (hF : ∀ S∈F, saturated G r S)
    (hm : ∀ S∈F, 0 ≤ m S) (xFull delta : ℝ) (hd : 0 ≤ delta)
    (hq : ∀ v, xFull + cover F m v = 1)
    (hOut : ∀ v e, e∈ports G v → outgoing G F m v e = delta) :
    delta = 0 ∧ xFull = 1 ∧ ∀ S∈F, m S = 0 := by
  classical
  have hz : delta = 0 := by
    by_contra hn
    have hp : 0 < delta := lt_of_le_of_ne hd (Ne.symm hn)
    refine M07.V80.impossible_saturated_balance_nonempty G h3 F
      (fun S => m S / delta) hF (fun S h => div_nonneg (hm S h) hd) ((1-xFull)/delta) ?_ ?_ ht
    · intro v
      rw [cover_scaled]
      congr 1
      linarith [hq v]
    · intro v e he
      rw [outgoing_scaled G,hOut v e he,div_self (ne_of_gt hp)]
  have hw (S : Finset V) (hS : S ∈ F) : m S = 0 := by
    have hs := hF S hS
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by have := h3 S hs.1.1 hs.2.1; omega : 0 < (cut G S).card)
    obtain ⟨v,hv,hve⟩ := (show ∃ v, v ∈ S ∧ v ∈ G.ends e by
      have hh := (Finset.mem_filter.mp he).2
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ G.ends e).card)
      exact ⟨v,Finset.mem_inter.mp hv⟩)
    have hport := (mem_ports G v e).mpr hve
    have hnot := (exit_is_a_cut G hv hport).mpr he
    have hh := Finset.single_le_sum (f := fun T => if v ∈ T ∧ e ∉ inside G T then m T else 0)
      (fun T hT => by dsimp only; split <;> simp [hm T hT]) hS
    simp only [hv,hnot,and_self,if_true] at hh
    change m S ≤ outgoing G F m v e at hh
    rw [hOut v e hport,hz] at hh
    exact le_antisymm hh (hm S hS)
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcov : cover F m v = 0 := by
    unfold cover
    exact Finset.sum_eq_zero (fun S hS => by simp [hw S hS])
  exact ⟨hz,by simpa [hcov] using hq v,hw⟩

end TIR2.V81.Triangle
#print axioms TIR2.V81.Triangle.cover_scaled
#print axioms TIR2.V81.Triangle.outgoing_scaled
#print axioms TIR2.V81.Triangle.triangle_projected_rigidity
