import M07V80RigidityOrder
import M07V78Cut
import M07V80OrderFinal

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72
namespace M07.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

theorem cut3_univ_eligible (h3 : TIR2.V80.Cut3 G) (hn : 0 < Fintype.card V) :
    eligible G (Finset.univ : Finset V) := by
  refine ⟨Finset.card_pos.mp (by simpa only [Finset.card_univ] using hn),?_,?_⟩
  · rw [allEdgesInside]
    intro S hsub hS hproper
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by have := h3 S hS hproper; omega : 0 < (cut G S).card)
    exact ⟨e,Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  · intro v _
    rw [allEdgesInside]
    rw [subdegree,Finset.univ_inter,show (ports G v).card = 3 from G.cubic v]; decide

theorem all_orders_of_bipolar (hn : 6 ≤ Fintype.card V)
    (bipolar : ∀ a b, a ≠ b → ∀ e : E, G.ends e = {a,b} →
      ∃ (f : V → ℕ) (s : V), Nonempty (TIR2.V80.Bipolar G f s a b)) :
    ∀ e : E, ∃ O : OrderWitness G, e ∈ O.E1 := by
  intro e
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp (G.loopless e)
  obtain ⟨f,s,⟨o⟩⟩ := bipolar a b hab e he
  exact ⟨TIR2.V80.orderWitness G o e he hn,TIR2.V80.terminal_in_orderWitness G o e he hn⟩

theorem budget_card (q : V → ℚ) (cap : ∀ v,q v ≤ 1/6) (total : ∑ v,q v=1) :
    6 ≤ Fintype.card V := by
  have cap' v : (q v : ℝ) ≤ 1/6 := by simpa using (Rat.cast_le (K := ℝ)).mpr (cap v)
  have total' : ∑ v,(q v : ℝ) = 1 := by exact_mod_cast total
  exact M06.V77.card_at_least_six (fun v => (q v : ℝ)) cap' total'

#print axioms cut3_univ_eligible
#print axioms all_orders_of_bipolar
#print axioms budget_card

theorem all_orders_of_cut3 (h3 : TIR2.V80.Cut3 G) (hn : 6 ≤ Fintype.card V) :
    ∀ e : E, ∃ O : OrderWitness G, e ∈ O.E1 :=
  all_orders_of_bipolar G hn (fun _ _ h _ he => TIR2.V80.terminal_bipolar G h3 h he)

/-- v80.1 on the reduced optimal face, allowing zero vertex-budget weights. -/
theorem geometric_rigidity {r : V → ℝ} (hr : ∀ v,0 ≤ r v) (cap : ∀ v,r v ≤ 1/6)
    (total : ∑ v,r v=1) (budget : ∀ S,eligible G S → 6 ≤ cost G r S)
    (D : OptimalData G r)
    (con : ∀ u i v j,D.sels u i = D.sels v j →
      (D.localFace u).T i = (D.localFace v).T j) : Canonical G D := by
  have hn := M06.V77.card_at_least_six r cap total
  have h3 := M07.V78.cut3_of_budget G r hr total budget
  have hu := cut3_univ_eligible G h3 (by omega)
  have hc : cutConnected G Finset.univ Finset.univ := by simpa only [allEdgesInside] using hu.2.1
  exact canonical_with_orders D cap total con hc (all_orders_of_cut3 G h3 hn) hu.1.choose

/-- v80.1 for the original literal full LP, with explicit rational admissibility
witness (the LP variables and value are real). -/
theorem physical_value_and_unique (L : Labelling G)
    (q : V → ℚ) (hq : ∀ v,0 ≤ q v ∧ q v ≤ 1/6)
    (hb : geomBudget G q) (total : ∑ v,q v=1) :
    ∃! z : M06.Bridge.PhysicalCols L → ℝ, M06.Bridge.PhysicalFeasible L z ∧
      (∑ c, z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : M06.Bridge.PhysicalCols L → ℝ, M06.Bridge.PhysicalFeasible L w → (∑ c,w c) ≤ ∑ c,z c := by
  have h3 := M07.V78.rational_cut3 G q (fun v => (hq v).1) total hb
  have hn := budget_card q (fun v => (hq v).2) total
  exact physical_value_and_unique_with_orders L q (cut3_univ_eligible G h3 (by omega)) hq hb total
    (all_orders_of_cut3 G h3 hn)

/-- Identify the actual optimum as the canonical partition. -/
theorem physical_optimum_is_partition (L : Labelling G)
    (q : V → ℚ) (hu : eligible G Finset.univ)
    (hq : ∀ v,0 ≤ q v ∧ q v ≤ 1/6)
    (hb : geomBudget G q) (total : ∑ v,q v=1)
    (z : M06.Bridge.PhysicalCols L → ℝ) (hz : M06.Bridge.PhysicalFeasible L z)
    (hv : (∑ c, z c) = (Fintype.card V:ℝ) + 1) :
    (∀ a, z (M06.Bridge.physicalEquiv L (M06.Bridge.buildPartition L hu a)) = 1) ∧
    (∀ c, (∀ a, M06.Bridge.physicalEquiv L (M06.Bridge.buildPartition L hu a) ≠ c) → z c = 0) := by
  have h3 := M07.V78.rational_cut3 G q (fun v => (hq v).1) total hb
  have hn := budget_card q (fun v => (hq v).2) total
  exact physical_optimum_is_partition_with_orders L q hu hq hb total
    (all_orders_of_cut3 G h3 hn) z hz hv

theorem order_exists (h3 : TIR2.V80.Cut3 G) (hn : 6 ≤ Fintype.card V) :
    Nonempty (OrderWitness G) := by
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hV
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [show (ports G v).card=3 from G.cubic v]; decide :
    0 < (ports G v).card)
  obtain ⟨O,_⟩ := all_orders_of_cut3 G h3 hn e
  exact ⟨O⟩

/-- Independent v80.4, with no parity or budget hypotheses. -/
theorem support_mass_bound (h3 : TIR2.V80.Cut3 G) (hn : 6 ≤ Fintype.card V)
    (F : Finset (Finset V)) (m : Finset V → ℝ)
    (hF : ∀ S∈F, eligible G S) (hm : ∀ S∈F, 0 ≤ m S) (k : ℝ)
    (hk : ∀ v, M06.V77.cover F m v = k)
    (unit : ∀ v e, e∈ports G v → M06.V77.outgoing G F m v e = 1) :
    (∑ S ∈ F,m S) ≤ k + (Fintype.card V : ℝ)/2 - 1 :=
  weighted_support_bound (order_exists G h3 hn).some F m hF hm k hk unit

/-- The saturated equilibrium is incompatible without any parity equations. -/
theorem impossible_saturated_balance (h3 : TIR2.V80.Cut3 G) (hn : 6 ≤ Fintype.card V) {r : V → ℝ}
    (F : Finset (Finset V)) (m : Finset V → ℝ)
    (hF : ∀ S∈F, M06.V77.saturated G r S) (hm : ∀ S∈F, 0 ≤ m S) (k : ℝ)
    (hk : ∀ v, M06.V77.cover F m v = k)
    (unit : ∀ v e, e∈ports G v → M06.V77.outgoing G F m v e = 1) (total : ∑ v,r v=1) :
    False :=
  saturated_unit_balance_impossible (order_exists G h3 hn).some F m hF hm k hk unit total

#print axioms all_orders_of_cut3
#print axioms geometric_rigidity
#print axioms physical_value_and_unique
#print axioms physical_optimum_is_partition
#print axioms order_exists
#print axioms support_mass_bound
#print axioms impossible_saturated_balance

end M07.V80
