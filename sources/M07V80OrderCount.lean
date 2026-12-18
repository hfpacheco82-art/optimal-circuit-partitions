import M07V80OrderCuts

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

noncomputable def earlier (f : V → ℕ) (v : V) : Finset E :=
  by classical exact (ports G v).filter fun e => ∃ w ∈ G.ends e, f w < f v

noncomputable def later (f : V → ℕ) (v : V) : Finset E := ports G v \ earlier G f v

noncomputable def W (f : V → ℕ) : Finset V := Finset.univ.filter fun v => (earlier G f v).card = 1

structure Bipolar (f : V → ℕ) (s u t : V) where
  inj : Function.Injective f
  su : s ≠ u
  ut : u ≠ t
  st : s ≠ t
  first : ∀ v, v ≠ s → f s < f v
  last : ∀ v, v ≠ t → f v < f t
  penult : ∀ v, v ≠ t → v ≠ u → f v < f u
  source : ∀ v, v ≠ s → (earlier G f v).Nonempty
  sink : ∀ v, v ≠ t → (later G f v).Nonempty

theorem earlier_spec (f : V → ℕ) {v : V} {e : E} :
    e ∈ earlier G f v ↔ e ∈ ports G v ∧ ∃ w ∈ G.ends e, f w < f v := by
  simp [earlier]

theorem earlier_sub (f : V → ℕ) (v : V) : earlier G f v ⊆ ports G v :=
  fun _ h => ((earlier_spec G f).mp h).1

theorem card_earlier_later (f : V → ℕ) (v : V) :
    (later G f v).card + (earlier G f v).card = 3 := by
  rw [later,Finset.card_sdiff_add_card_eq_card (earlier_sub G f v)]
  exact G.cubic v

theorem earlier_disjoint_inside_at_first (f : V → ℕ) {S : Finset V} {v : V}
    (hv : v ∈ S) (hmin : ∀ w ∈ S, f v ≤ f w) :
    Disjoint (inside G S ∩ ports G v) (earlier G f v) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨_,w,hw,hlt⟩ := (earlier_spec G f).mp hf
  have hwS := (mem_inside_iff_endpoints G).mp (Finset.mem_inter.mp he).1 hw
  exact (not_lt_of_ge (hmin w hwS)) hlt

/-- The attribution at the first occupied vertex uses the actual ports. It
does not require connectedness or saturated budget of the occupied support. -/
theorem first_attribution (f : V → ℕ) {s u t : V} (o : Bipolar G f s u t)
    (prev : V → E) (hprev : ∀ v ∈ W G f, prev v ∈ earlier G f v)
    (S : Finset V) (hne : S.Nonempty)
    (hdeg : ∀ v ∈ S, 2 ≤ subdegree G (inside G S) v) :
    1 ≤ (if s ∈ S then 1 else 0) +
      ((W G f).filter fun v => v ∈ S ∧ prev v ∈ cut G S).card := by
  by_cases hs : s ∈ S
  · simp [hs]
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S f hne
  have hvs : v ≠ s := fun h => hs (h ▸ hv)
  have hc : (earlier G f v).card ≤ 1 := by
    have hu : (inside G S ∩ ports G v) ∪ earlier G f v ⊆ ports G v :=
      Finset.union_subset Finset.inter_subset_right (earlier_sub G f v)
    have h := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint (earlier_disjoint_inside_at_first G f hv hmin),
      (show (ports G v).card = 3 from G.cubic v)] at h
    have hd := hdeg v hv
    change 2 ≤ (inside G S ∩ ports G v).card at hd
    omega
  have hp := Finset.card_pos.mpr (o.source v hvs)
  have hW : v ∈ W G f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  obtain ⟨hpv,w,hw,hlt⟩ := (earlier_spec G f).mp (hprev v hW)
  have hwS : w ∉ S := fun h => (not_lt_of_ge (hmin w h)) hlt
  have hends : G.ends (prev v) = {v,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨(mem_ports G v _).mp hpv,
        Finset.singleton_subset_iff.mpr hw⟩
    · rw [G.loopless]
      have hne : v ≠ w := fun h => hwS (h ▸ hv)
      simp [hne]
  have hpos : 0 < ((W G f).filter fun z => z ∈ S ∧ prev z ∈ cut G S).card :=
    Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hW,hv,cut_of_endpoints G S hends hv hwS⟩⟩
  simp only [hs,if_false,zero_add]
  omega

#print axioms first_attribution
end TIR2.V80
