import M06V73Triple

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core

namespace M06.V73
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem weighted_pair_lower (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (I J : Finset V) (w : V) (hj : J ⊆ I) (hw : w ∈ I) (hwj : w ∉ J) :
    (J.card : ℝ) + 1 ≤ I.card ∧
    (∑ z ∈ J, r z) + r w ≤ ∑ z ∈ I, r z := by
  have hins : insert w J ⊆ I := Finset.insert_subset_iff.mpr ⟨hw,hj⟩
  have hcard := Finset.card_le_card hins
  rw [Finset.card_insert_of_not_mem hwj] at hcard
  refine ⟨by exact_mod_cast hcard,?_⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hins (f := r) (fun u _ _ => (hr u).le)
  rwa [Finset.sum_insert hwj,add_comm] at h

theorem pair_stats (r : V → ℝ) (I : Finset V)
    (h : (I.card = 2 ∧ (inside G I).card = 1) ∨ (I.card = 3 ∧ (inside G I).card = 2)) :
    cost G r I = 6 * (∑ z ∈ I, r z) + I.card + 2 := by
  rw [cost_count]
  rcases h with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] <;> push_cast <;> ring

/-- The three distinct exits force the local inequality.  There is no
submodular loss in summing the three sets once the pairwise uncovered-edge
sets are empty.  Equality forces the triple intersection to be the center
alone and every pair intersection to be its two prescribed vertices. -/
theorem local_bound_and_tight (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (A B C : Finset V) (v a b c : V)
    (hA : eligible G A) (hB : eligible G B) (hC : eligible G C)
    (hsa : cost G r A = 6) (hsb : cost G r B = 6) (hsc : cost G r C = 6)
    (hva : v ∈ A) (hvb : v ∈ B) (hvc : v ∈ C)
    (ha : a ∈ A ∩ B) (han : a ∉ C)
    (hb : b ∈ A ∩ C) (hbn : b ∉ B)
    (hc : c ∈ B ∩ C) (hcn : c ∉ A)
    (hdab : subdegree G (inside G (A ∩ B)) v = 1)
    (hdac : subdegree G (inside G (A ∩ C)) v = 1)
    (hdbc : subdegree G (inside G (B ∩ C)) v = 1)
    (hJfree : inside G ((A ∩ B) ∩ C) = ∅) :
    2 * r v + r a + r b + r c ≤ 1 / 2 ∧
    (2 * r v + r a + r b + r c = 1 / 2 →
      A ∩ B = {v,a} ∧ A ∩ C = {v,b} ∧ B ∩ C = {v,c}) := by
  let J := (A ∩ B) ∩ C
  have hvab : v ∈ A ∩ B := Finset.mem_inter.mpr ⟨hva,hvb⟩
  have hvac : v ∈ A ∩ C := Finset.mem_inter.mpr ⟨hva,hvc⟩
  have hvbc : v ∈ B ∩ C := Finset.mem_inter.mpr ⟨hvb,hvc⟩
  have hvJ : v ∈ J := Finset.mem_inter.mpr ⟨hvab,hvc⟩
  have eab := eligible_union G A B hA hB ⟨v,hvab⟩
  have eac := eligible_union G A C hA hC ⟨v,hvac⟩
  have ebc := eligible_union G B C hB hC ⟨v,hvbc⟩
  have eall := eligible_union G (A ∪ B) C eab hC
    ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hva),hvc⟩⟩
  obtain ⟨pab,cab⟩ := pair_intersection G r hr budget A B v hvab hdab hsa hsb (budget _ eab)
  obtain ⟨pac,cac⟩ := pair_intersection G r hr budget A C v hvac hdac hsa hsc (budget _ eac)
  obtain ⟨pbc,cbc⟩ := pair_intersection G r hr budget B C v hvbc hdbc hsb hsc (budget _ ebc)
  have heq := cost_triple_ie G r A B C cab cac cbc
  rw [hsa,hsb,hsc,pair_stats G r _ pab,pair_stats G r _ pac,pair_stats G r _ pbc] at heq
  have hj : cost G r J = 6 * (∑ z ∈ J, r z) + 3 * J.card := by
    rw [cost_count]
    change inside G J = ∅ at hJfree
    simp [hJfree]
  change cost G r J = _ at hj
  change _ = _ - _ - _ - _ + cost G r J at heq
  rw [hj] at heq
  have JAB : J ⊆ A ∩ B := Finset.inter_subset_left
  have JAC : J ⊆ A ∩ C := fun _ h => Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1, (Finset.mem_inter.mp h).2⟩
  have JBC : J ⊆ B ∩ C := fun _ h => Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2, (Finset.mem_inter.mp h).2⟩
  obtain ⟨dab,wab⟩ := weighted_pair_lower r hr (A ∩ B) J a JAB ha (fun h => han (Finset.mem_inter.mp h).2)
  obtain ⟨dac,wac⟩ := weighted_pair_lower r hr (A ∩ C) J b JAC hb
    (fun h => hbn (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2)
  obtain ⟨dbc,wbc⟩ := weighted_pair_lower r hr (B ∩ C) J c JBC hc
    (fun h => hcn (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1)
  have hsum : r v ≤ ∑ z ∈ J, r z := by
    have H := Finset.sum_erase_add (f := r) J hvJ
    have H' := Finset.sum_nonneg (s := J.erase v) (f := r) (fun u _ => (hr u).le)
    linarith
  have hU := budget _ eall
  refine ⟨by linarith,?_⟩
  intro htight
  have hsum' : (∑ z ∈ J, r z) = r v := by linarith
  have Jeq : J = {v} := by
    apply Finset.Subset.antisymm
    · intro u hu
      apply Finset.mem_singleton.mpr
      by_contra hn
      have hh := Finset.sum_erase_add (f := r) J hvJ
      have hpos := Finset.sum_pos (s := J.erase v) (fun x _ => hr x)
        ⟨u,Finset.mem_erase.mpr ⟨hn,hu⟩⟩
      linarith
    · exact Finset.singleton_subset_iff.mpr hvJ
  have kab : ((A ∩ B).card : ℝ) = J.card + 1 := by linarith
  have kac : ((A ∩ C).card : ℝ) = J.card + 1 := by linarith
  have kbc : ((B ∩ C).card : ℝ) = J.card + 1 := by linarith
  rw [Jeq,Finset.card_singleton] at kab kac kbc
  have asSet (I : Finset V) (w : V) (hV : v ∈ I) (hw : w ∈ I)
      (hn : v ≠ w) (h : (I.card : ℝ) = (1 : ℕ) + 1) : I = {v,w} := by
    have hi : I.card = 2 := by exact_mod_cast h
    apply (Finset.eq_of_subset_of_card_le (show ({v,w} : Finset V) ⊆ I by exact Finset.insert_subset_iff.mpr ⟨hV,Finset.singleton_subset_iff.mpr hw⟩) ?_).symm
    rw [Finset.card_pair hn,hi]
  exact ⟨asSet _ _ hvab ha (fun h => han (h ▸ hvc)) kab,
    asSet _ _ hvac hb (fun h => hbn (h ▸ hvb)) kac,
    asSet _ _ hvbc hc (fun h => hcn (h ▸ hva)) kbc⟩

#print axioms M06.V73.local_bound_and_tight
end M06.V73
