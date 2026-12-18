import M04V64Budget
import V57Boundary

open M04.Budget
open TIR2.V57.Geometry
open scoped BigOperators

namespace M04.Geometry
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem inside_bound (g : Network V E) (s : Finset V) :
    (inside g s).card ≤ s.card.choose 2 := by
  have hh : (inside g s).image g.ends ⊆ s.powersetCard 2 := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    have hc : (s ∩ g.ends e).card = 2 := (Finset.mem_filter.mp he).2
    have heq : s ∩ g.ends e = g.ends e :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc,g.loopless])
    apply Finset.mem_powersetCard.mpr
    exact ⟨heq ▸ Finset.inter_subset_left, g.loopless e⟩
  have := Finset.card_le_card hh
  rwa [Finset.card_image_of_injective _ g.simple, Finset.card_powersetCard] at this

theorem cubic_uniform_bound (g : Network V E) (m : 6 ≤ Fintype.card V)
    (connected : ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ → (cut g s).Nonempty)
    {s : Finset V} (hs : 3 ≤ s.card) : 6 ≤ s.card + (cut g s).card := by
  by_cases h : s.card ≥ 6
  · omega
  have hproper : s ≠ Finset.univ := by
    intro he
    rw [he,Finset.card_univ] at h
    omega
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  have hc := Finset.card_pos.mpr (connected s hn hproper)
  have hb := inside_bound g s
  have hd := local_double_count g s
  have cases' : s.card = 3 ∨ s.card = 4 ∨ s.card = 5 := by omega
  rcases cases' with h3|h4|h5
  · rw [h3] at hb hd
    norm_num at hb hd
    omega
  · rw [h4] at hd
    omega
  · omega

theorem triangle_boundary (g : Network V E) {s : Finset V}
    (htri : s.card = 3) (hedges : (inside g s).card = 3) :
    (cut g s).card = 3 := by
  have h := local_double_count g s
  rw [htri,hedges] at h
  omega

theorem cubic_separator_exact (g : Network V E) (m : 6 ≤ Fintype.card V)
    (connected : ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ → (cut g s).Nonempty)
    (p : Finset V → Prop) (hcard : ∀ s, p s → 3 ≤ s.card)
    (cover : ∀ x : V, ∃ s, p s ∧ s.card = 3 ∧ (inside g s).card = 3 ∧ x ∈ s) :
    (∃ r, Feasible p (fun s => (cut g s).card) r) ∧
    ∀ r, Feasible p (fun s => (cut g s).card) r →
      r = (fun _ => 1/6) ∧ (∑ x, r x) = (Fintype.card V : ℚ)/6 := by
  have hc : ∀ x : V, ∃ s, p s ∧ s.card = 3 ∧ (cut g s).card = 3 ∧ x ∈ s := by
    intro x
    obtain ⟨s,hp,hn,he,hx⟩ := cover x
    exact ⟨s,hp,hn,triangle_boundary g hn he,hx⟩
  have hb : ∀ s, p s → 6 ≤ s.card + (cut g s).card :=
    fun s hs => cubic_uniform_bound g m connected (hcard s hs)
  have ht := exact_budget_of_triangles p (fun s => (cut g s).card) hc hb
  exact ⟨ht.1,fun r hr =>
    ⟨(only_uniform_of_triangles p (fun s => (cut g s).card) hc hb r).1 hr, ht.2 r hr⟩⟩

end M04.Geometry
