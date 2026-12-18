import M06V73Intersections

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core

namespace M06.V73
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem eligible_union (A B : Finset V) (hA : eligible G A) (hB : eligible G B)
    (hi : (A ∩ B).Nonempty) : eligible G (A ∪ B) := by
  refine ⟨hA.1.mono Finset.subset_union_left,?_,?_⟩
  · intro U hU hne hneq
    obtain ⟨p,hp⟩ := hne
    obtain ⟨q,hq⟩ := hi
    have goal (S : Finset V) (hs : S ⊆ A ∪ B) (hc : cutConnected G S (inside G S))
        (h₁ : ∃ v, v ∈ U ∧ v ∈ S) (h₂ : ∃ v, v ∉ U ∧ v ∈ S) :
        ∃ e ∈ inside G (A ∪ B), (U ∩ G.ends e).card = 1 := by
      obtain ⟨v,hv,hvs⟩ := h₁
      obtain ⟨w,hw,hws⟩ := h₂
      obtain ⟨e,he,hec⟩ := hc (U ∩ S) Finset.inter_subset_right ⟨v,Finset.mem_inter.mpr ⟨hv,hvs⟩⟩
        (fun h => hw ((Finset.mem_inter.mp (h ▸ hws)).1))
      have hES := (mem_inside_iff_endpoints G).mp he
      have hh : (U ∩ S) ∩ G.ends e = U ∩ G.ends e := by
        ext z
        simp only [Finset.mem_inter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hES h.2⟩,h.2⟩⟩
      exact ⟨e,internal_mono G hs he,hh ▸ hec⟩
    have hout : ∃ w ∈ A ∪ B, w ∉ U := by
      by_contra! h
      exact hneq (Finset.Subset.antisymm hU h)
    obtain ⟨w,hw,hw'⟩ := hout
    have hp' := Finset.mem_union.mp (hU hp)
    obtain ⟨hqA,hqB⟩ := Finset.mem_inter.mp hq
    have hwAB := Finset.mem_union.mp hw
    by_cases hqU : q ∈ U
    · rcases hwAB with h|h
      · exact goal A Finset.subset_union_left hA.2.1 ⟨q,hqU,hqA⟩ ⟨w,hw',h⟩
      · exact goal B Finset.subset_union_right hB.2.1 ⟨q,hqU,hqB⟩ ⟨w,hw',h⟩
    · rcases hp' with h|h
      · exact goal A Finset.subset_union_left hA.2.1 ⟨p,hp,h⟩ ⟨q,hqU,hqA⟩
      · exact goal B Finset.subset_union_right hB.2.1 ⟨p,hp,h⟩ ⟨q,hqU,hqB⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact (hA.2.2 v h).trans (subdegree_mono G v (internal_mono G Finset.subset_union_left))
    · exact (hB.2.2 v h).trans (subdegree_mono G v (internal_mono G Finset.subset_union_right))

theorem inside_union_of_cross_empty (A B : Finset V) (h : cross G A B = ∅) :
    inside G (A ∪ B) = inside G A ∪ inside G B :=
  Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp h)
    (Finset.union_subset (internal_mono G Finset.subset_union_left) (internal_mono G Finset.subset_union_right))

theorem inside_triple_union (A B C : Finset V)
    (ab : cross G A B = ∅) (ac : cross G A C = ∅) (bc : cross G B C = ∅) :
    inside G ((A ∪ B) ∪ C) = (inside G A ∪ inside G B) ∪ inside G C := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp (G.loopless e)
    have h := (mem_inside_iff_endpoints G).mp he
    have ha := h (show a ∈ G.ends e by simp [heq])
    have hb := h (show b ∈ G.ends e by simp [heq])
    simp only [Finset.mem_union] at ha hb ⊢
    have memPair (X Y : Finset V) (hc : cross G X Y = ∅) (ha : a ∈ X) (hb : b ∈ Y) :
        e ∈ inside G X ∨ e ∈ inside G Y := by
      apply Finset.mem_union.mp
      rw [← inside_union_of_cross_empty G X Y hc]
      apply (mem_inside_iff_endpoints G).mpr
      simp [heq,Finset.insert_subset_iff, ha, hb]
    have same (X : Finset V) (ha : a ∈ X) (hb : b ∈ X) : e ∈ inside G X := by
      apply (mem_inside_iff_endpoints G).mpr
      simp [heq,Finset.insert_subset_iff, ha, hb]
    have symm (X Y : Finset V) (hc : cross G X Y = ∅) : cross G Y X = ∅ := by
      simpa only [cross,Finset.union_comm] using hc
    rcases ha with (ha|ha)|ha <;> rcases hb with (hb|hb)|hb
    · exact Or.inl (Or.inl (same A ha hb))
    · exact Or.inl (memPair A B ab ha hb)
    · rcases memPair A C ac ha hb with h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inl (memPair B A (symm A B ab) ha hb).symm
    · exact Or.inl (Or.inr (same B ha hb))
    · rcases memPair B C bc ha hb with h|h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases memPair C A (symm A C ac) ha hb with h|h
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    · rcases memPair C B (symm B C bc) ha hb with h|h
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · exact Or.inr (same C ha hb)
  · apply Finset.union_subset
    · exact Finset.union_subset
        (internal_mono G (Finset.subset_union_left.trans Finset.subset_union_left))
        (internal_mono G (Finset.subset_union_right.trans Finset.subset_union_left))
    · exact internal_mono G Finset.subset_union_right

theorem triple_sum_ie {X : Type*} [DecidableEq X] (r : X → ℝ) (A B C : Finset X) :
    (∑ z ∈ (A ∪ B) ∪ C, r z) =
    (∑ z ∈ A, r z) + (∑ z ∈ B, r z) + (∑ z ∈ C, r z) -
    (∑ z ∈ A ∩ B, r z) - (∑ z ∈ A ∩ C, r z) - (∑ z ∈ B ∩ C, r z) +
    (∑ z ∈ (A ∩ B) ∩ C, r z) := by
  have H (P Q : Finset X) : (∑ z ∈ P ∪ Q, r z) + (∑ z ∈ P ∩ Q, r z) =
      (∑ z ∈ P, r z) + (∑ z ∈ Q, r z) := Finset.sum_union_inter
  have hh := H (A ∪ B) C
  have h₃ := H (A ∩ C) (B ∩ C)
  have heq : (A ∩ C) ∩ (B ∩ C) = (A ∩ B) ∩ C := by
    ext x; simp only [Finset.mem_inter]; tauto
  rw [heq,← Finset.union_inter_distrib_right] at h₃
  linarith [H A B]

theorem cost_triple_ie (r : V → ℝ) (A B C : Finset V)
    (ab : cross G A B = ∅) (ac : cross G A C = ∅) (bc : cross G B C = ∅) :
    cost G r ((A ∪ B) ∪ C) =
      cost G r A + cost G r B + cost G r C -
      cost G r (A ∩ B) - cost G r (A ∩ C) - cost G r (B ∩ C) +
      cost G r ((A ∩ B) ∩ C) := by
  have hv := triple_sum_ie (fun _ : V => 1) A B C
  have he := triple_sum_ie (fun _ : E => 1) (inside G A) (inside G B) (inside G C)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hv he
  rw [← inside_inter,← inside_inter,← inside_inter,← inside_inter,
    ← inside_triple_union G A B C ab ac bc] at he
  simp only [cost_count]
  linarith [triple_sum_ie r A B C]

#print axioms M06.V73.eligible_union
#print axioms M06.V73.cost_triple_ie
end M06.V73
