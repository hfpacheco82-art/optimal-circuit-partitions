import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

namespace M06V76

abbrev PetVertex := Fin 5 × Bool

def petAdj (i j : PetVertex) : Prop :=
  (i.1 = j.1 ∧ i.2 ≠ j.2) ∨
  (i.2 = j.2 ∧ if i.2 then (j.1 = i.1+2 ∨ i.1 = j.1+2)
                    else (j.1 = i.1+1 ∨ i.1 = j.1+1))
instance : DecidableRel petAdj := fun i j => by unfold petAdj; infer_instance

def neighbors {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    (i : V) : Finset V := Finset.univ.filter (adj i)

theorem pet_degree (i : PetVertex) : (neighbors petAdj i).card = 3 := by
  revert i
  decide

theorem pet_spokes (i : Fin 5) : petAdj (i,false) (i,true) := by
  exact Or.inl ⟨rfl, by change false ≠ true; decide⟩
theorem pet_rim (i : Fin 5) : petAdj (i,false) (i+1,false) := by
  exact Or.inr ⟨rfl, Or.inl rfl⟩
theorem pet_star (i : Fin 5) : petAdj (i,true) (i+2,true) := by
  exact Or.inr ⟨rfl, Or.inl rfl⟩

theorem pet_adj_map {V : Type*} (adj : V → V → Prop) (w : PetVertex → V) (symm : Symmetric adj)
    (rim : ∀ i, adj (w (i,false)) (w (i+1,false)))
    (spoke : ∀ i, adj (w (i,false)) (w (i,true)))
    (star : ∀ i, adj (w (i,true)) (w (i+2,true)))
    {i j : PetVertex} (h : petAdj i j) : adj (w i) (w j) := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  change petAdj (a,u) (b,v) at h
  rcases h with ⟨h,hh⟩ | ⟨h,hh⟩
  · have hab : a=b := h
    subst b
    cases u <;> cases v
    · exact (hh rfl).elim
    · exact spoke a
    · exact symm (spoke a)
    · exact (hh rfl).elim
  · have huv : u=v := h
    subst v
    cases u
    · change b=a+1 ∨ a=b+1 at hh
      rcases hh with hh | hh
      · subst b; exact rim a
      · subst a; exact symm (rim b)
    · change b=a+2 ∨ a=b+2 at hh
      rcases hh with hh | hh
      · subst b; exact star a
      · subst a; exact symm (star b)

/-- A connected cubic graph containing the full Petersen configuration is Petersen. -/
theorem petersen_closure {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (symm : Symmetric adj)
    (con : ∀ i j, Relation.ReflTransGen adj i j) (cubic : ∀ v, (neighbors adj v).card = 3)
    (w : PetVertex ↪ V)
    (rim : ∀ i, adj (w (i,false)) (w (i+1,false)))
    (spoke : ∀ i, adj (w (i,false)) (w (i,true)))
    (star : ∀ i, adj (w (i,true)) (w (i+2,true))) :
    Function.Surjective w ∧ ∀ i j, adj (w i) (w j) ↔ petAdj i j := by
  have neigh (i : PetVertex) : (neighbors petAdj i).map w = neighbors adj (w i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
      simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact pet_adj_map adj w symm rim spoke star hj
    · rw [Finset.card_map, cubic, pet_degree]
  have closed (i : PetVertex) {v : V} (h : adj (w i) v) : v ∈ Set.range w := by
    have hv : v ∈ neighbors adj (w i) := by simp [neighbors, h]
    rw [← neigh] at hv
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
    exact ⟨j,hj⟩
  refine ⟨?_, ?_⟩
  · intro v
    induction con (w (0,false)) v with
    | refl => exact ⟨(0,false),rfl⟩
    | @tail j k _ hstep ih =>
        obtain ⟨i,rfl⟩ := ih
        exact closed i hstep
  · intro i j
    refine ⟨?_, pet_adj_map adj w symm rim spoke star⟩
    intro h
    have hv : w j ∈ neighbors adj (w i) := by simp [neighbors, h]
    rw [← neigh] at hv
    obtain ⟨k,hk,hkj⟩ := Finset.mem_map.mp hv
    rw [w.injective hkj] at hk
    simpa [neighbors] using hk

theorem some_missing_petersen_star {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (symm : Symmetric adj)
    (con : ∀ i j, Relation.ReflTransGen adj i j) (cubic : ∀ v, (neighbors adj v).card = 3)
    (hn : 12 ≤ Fintype.card V) (w : PetVertex ↪ V)
    (rim : ∀ i, adj (w (i,false)) (w (i+1,false)))
    (spoke : ∀ i, adj (w (i,false)) (w (i,true))) :
    ∃ i, ¬adj (w (i,true)) (w (i+2,true)) := by
  by_contra! h
  have sur := (petersen_closure adj symm con cubic w rim spoke h).1
  have hc := Fintype.card_congr (Equiv.ofBijective w ⟨w.injective,sur⟩)
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  change 5 * 2 = Fintype.card V at hc
  omega

#print axioms pet_degree
#print axioms pet_spokes
#print axioms pet_rim
#print axioms pet_star
#print axioms pet_adj_map
#print axioms petersen_closure
#print axioms some_missing_petersen_star
end M06V76
