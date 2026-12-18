import M04V64Candidate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace M04.Budget

variable {V : Type*} [Fintype V] [DecidableEq V]

def Feasible (eligible : Finset V → Prop) (cut : Finset V → ℕ) (r : V → ℚ) : Prop :=
  (∀ v, 0 ≤ r v ∧ r v ≤ 1 / 6) ∧
  ∀ s, eligible s → 1 - (cut s : ℚ) / 6 ≤ ∑ v ∈ s, r v

theorem uniform_feasible (eligible : Finset V → Prop) (cut : Finset V → ℕ)
    (bounds : ∀ s, eligible s → 6 ≤ s.card + cut s) :
    Feasible eligible cut (fun _ => 1 / 6) := by
  constructor
  · intro v
    norm_num
  · intro s hs
    simp only [Finset.sum_const, nsmul_eq_mul]
    convert TIR2.V64Budget.uniform_budget_ok s.card (cut s) (bounds s hs) using 1 <;> ring

theorem triangle_subset_forces (eligible : Finset V → Prop) (cut : Finset V → ℕ)
    (r : V → ℚ) (hr : Feasible eligible cut r) (s : Finset V)
    (hs : eligible s) (hthree : s.card = 3) (hcut : cut s = 3) :
    ∀ x ∈ s, r x = 1 / 6 := by
  intro x hx
  have hall : ∀ y ∈ s, r y ≤ (1 : ℚ) / 6 := fun y _ => (hr.1 y).2
  have hsum := hr.2 s hs
  rw [hcut] at hsum
  have hrest := Finset.sum_le_sum (s := s.erase x)
    (fun y hy => hall y (Finset.mem_of_mem_erase hy))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx, hthree] at hrest
  have hdecomp := Finset.sum_erase_add (f := r) s hx
  norm_num at hrest hsum
  have heq : r x = 1 / 6 := by
    have := hall x hx
    linarith
  exact heq

theorem only_uniform_of_triangles (eligible : Finset V → Prop) (cut : Finset V → ℕ)
    (cover : ∀ x : V, ∃ s, eligible s ∧ s.card = 3 ∧ cut s = 3 ∧ x ∈ s)
    (bounds : ∀ s, eligible s → 6 ≤ s.card + cut s) (r : V → ℚ) :
    Feasible eligible cut r ↔ r = (fun _ => 1 / 6) := by
  constructor
  · intro hr
    funext x
    obtain ⟨s,hs,hthree,hcut,hx⟩ := cover x
    exact triangle_subset_forces eligible cut r hr s hs hthree hcut x hx
  · rintro rfl
    exact uniform_feasible eligible cut bounds

theorem exact_budget_of_triangles (eligible : Finset V → Prop) (cut : Finset V → ℕ)
    (cover : ∀ x : V, ∃ s, eligible s ∧ s.card = 3 ∧ cut s = 3 ∧ x ∈ s)
    (bounds : ∀ s, eligible s → 6 ≤ s.card + cut s) :
    (∃ r, Feasible eligible cut r) ∧
    ∀ r, Feasible eligible cut r → ∑ x, r x = (Fintype.card V : ℚ) / 6 := by
  refine ⟨⟨_,uniform_feasible eligible cut bounds⟩,?_⟩
  intro r hr
  rw [(only_uniform_of_triangles eligible cut cover bounds r).1 hr]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem uniform_separator_criterion (m k c : ℕ) (hm : 0 < m) :
    (1 : ℚ) - (c : ℚ) / 6 ≤ (k : ℚ) / (m : ℚ) ↔
      (m : ℤ) * c ≥ 6 * ((m : ℤ) - k) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm']
  constructor
  · intro h
    have h' : (m : ℚ) * c ≥ 6 * ((m : ℚ) - k) := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (m : ℚ) * c ≥ 6 * ((m : ℚ) - k) := by exact_mod_cast h
    linarith

end M04.Budget
