import M06V76Petersen

namespace M06V76

/-- At the missing pentagram edge a size-five crossing cannot be a cycle:
its exterior point has only its spoke available. The input guards are
the exclusive-edge lemma and endpoint-spoke transport. -/
theorem crossing_needs_extra_vertex {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (i : Fin 5) (w : PetVertex ↪ V)
    (S : Finset V)
    (a : w (i,false) ∈ S) (b : w (i+1,false) ∈ S) (c : w (i+2,false) ∈ S)
    (x : w (i,true) ∈ S) (z : w (i+2,true) ∈ S)
    (hb : ¬adj (w (i,true)) (w (i+1,false)))
    (hc : ¬adj (w (i,true)) (w (i+2,false)))
    (hx : ¬adj (w (i,true)) (w (i,true)))
    (hz : ¬adj (w (i,true)) (w (i+2,true)))
    (two : ∃ u v, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ adj (w (i,true)) u ∧ adj (w (i,true)) v) :
    5 < S.card := by
  let T : Finset V := {w (i,false), w (i+1,false), w (i+2,false), w (i,true), w (i+2,true)}
  have sub : T ⊆ S := by
    intro v hv
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h01 : ∀ i : Fin 5, i ≠ i+1 := by decide
  have h02 : ∀ i : Fin 5, i ≠ i+2 := by decide
  have h12 : ∀ i : Fin 5, i+1 ≠ i+2 := by decide
  have hcard : T.card = 5 := by
    have h₁ : w (i,false) ≠ w (i+1,false) := fun h => h01 i (congrArg Prod.fst (w.injective h))
    have h₂ : w (i,false) ≠ w (i+2,false) := fun h => h02 i (congrArg Prod.fst (w.injective h))
    have h₃ : w (i+1,false) ≠ w (i+2,false) := fun h => h12 i (congrArg Prod.fst (w.injective h))
    have h₄ : w (i,true) ≠ w (i+2,true) := fun h => h02 i (congrArg Prod.fst (w.injective h))
    have h₅ (j k : Fin 5) : w (j,false) ≠ w (k,true) := by
      intro h
      have hh := congrArg Prod.snd (w.injective h)
      cases hh
    simp [T, h₁,h₂,h₃,h₄,h₅]
  by_contra! h
  have heq : T = S := Finset.eq_of_subset_of_card_le sub (hcard ▸ h)
  obtain ⟨u,v,hu,hv,hn,hu',hv'⟩ := two
  have only (v : V) (hV : v ∈ S) (hA : adj (w (i,true)) v) : v = w (i,false) := by
    rw [← heq] at hV
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hV
    rcases hV with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (hb hA).elim
    · exact (hc hA).elim
    · exact (hx hA).elim
    · exact (hz hA).elim
  exact hn ((only u hu hu').trans (only v hv hv').symm)

/-- In an ordered positive triple family, if every unbranched support is
short, the positive witness at the missing pentagram edge must branch. -/
theorem some_crossing_branches {V : Type*} [DecidableEq V] [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (symm : Symmetric adj)
    (con : ∀ i j, Relation.ReflTransGen adj i j) (cubic : ∀ v, (neighbors adj v).card = 3)
    (hn : 12 ≤ Fintype.card V) (w : PetVertex ↪ V)
    (rim : ∀ i, adj (w (i,false)) (w (i+1,false)))
    (spoke : ∀ i, adj (w (i,false)) (w (i,true)))
    (S : Fin 5 → Finset V) (branch : Finset V → Prop)
    (short : ∀ i, ¬branch (S i) → (S i).card ≤ 5)
    (pts : ∀ i, w (i,false) ∈ S i ∧ w (i+1,false) ∈ S i ∧ w (i+2,false) ∈ S i ∧
       w (i,true) ∈ S i ∧ w (i+2,true) ∈ S i)
    (guards : ∀ i, ¬adj (w (i,true)) (w (i+1,false)) ∧
      ¬adj (w (i,true)) (w (i+2,false)) ∧ ¬adj (w (i,true)) (w (i,true)))
    (two : ∀ i, ∃ u v, u ∈ S i ∧ v ∈ S i ∧ u ≠ v ∧ adj (w (i,true)) u ∧ adj (w (i,true)) v) :
    ∃ i, branch (S i) := by
  obtain ⟨i,hi⟩ := some_missing_petersen_star adj symm con cubic hn w rim spoke
  obtain ⟨a,b,c,x,z⟩ := pts i
  obtain ⟨hb,hc,hx⟩ := guards i
  have hcard := crossing_needs_extra_vertex adj i w (S i) a b c x z hb hc hx hi (two i)
  exact ⟨i, Classical.byContradiction (fun hb => Nat.not_lt_of_ge (short i hb) hcard)⟩

#print axioms crossing_needs_extra_vertex
#print axioms some_crossing_branches
end M06V76
