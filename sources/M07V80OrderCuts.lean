import M06V73Cycles
import M05V72Separators

open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

theorem endpoints_of_cut (S : Finset V) {e : E} (he : e ∈ cut G S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.ends e = {a,b} := by
  have hc := (Finset.mem_filter.mp he).2
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ G.ends e).card)
  have hsub : S ∩ G.ends e ⊆ G.ends e := Finset.inter_subset_right
  have hds := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨b,hb⟩ := Finset.card_pos.mp
    (by have := G.loopless e; omega : 0 < (G.ends e \ (S ∩ G.ends e)).card)
  rcases Finset.mem_inter.mp ha with ⟨haS,haE⟩
  rcases Finset.mem_sdiff.mp hb with ⟨hbE,hbNE⟩
  have hbS : b ∉ S := fun h => hbNE (Finset.mem_inter.mpr ⟨h,hbE⟩)
  have hab : a ≠ b := fun h => hbS (h ▸ haS)
  refine ⟨a,b,haS,hbS,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [G.loopless]
    simp [hab]

theorem cut_of_endpoints (S : Finset V) {e : E} {a b : V}
    (he : G.ends e = {a,b}) (ha : a ∈ S) (hb : b ∉ S) : e ∈ cut G S := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have h : S ∩ G.ends e = {a} := by
    ext x; rw [he]
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hx,rfl | rfl⟩
      · rfl
      · exact (hb hx).elim
    · rintro rfl
      exact ⟨ha,Or.inl rfl⟩
  rw [h,Finset.card_singleton]

def Cut3 : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ (cut G S).card

/-- Deleting a block with fewer than six exterior edges preserves all cut
connections in its complement. This covers one vertex and the ends of an edge. -/
theorem cut_after_delete (h3 : Cut3 G) (D S T : Finset V)
    (hSD : Disjoint S D) (hTD : Disjoint T D) (hST : Disjoint S T)
    (hcover : ∀ x : V, x ∈ S ∨ x ∈ T ∨ x ∈ D)
    (hS : S.Nonempty) (hT : T.Nonempty) (hD : (cut G D).card < 6) :
    ∃ e a b, a ∈ S ∧ b ∈ T ∧ G.ends e = {a,b} := by
  by_contra hn
  push_neg at hn
  have hsplit (e : E) (he : e ∈ cut G S) : e ∈ cut G D ∧ e ∉ cut G T := by
    obtain ⟨a,b,ha,hb,hab⟩ := endpoints_of_cut G S he
    have haD := Finset.disjoint_left.mp hSD ha
    have haT := Finset.disjoint_left.mp hST ha
    have hbT : b ∉ T := fun h => hn e a b ha h hab
    have hbD := (hcover b).resolve_left hb |>.resolve_left hbT
    refine ⟨cut_of_endpoints G D (by rwa [Finset.pair_comm]) hbD haD,?_⟩
    intro ht
    obtain ⟨x,_,hx,_,hxE⟩ := endpoints_of_cut G T ht
    have : x ∈ G.ends e := by simp [hxE]
    rw [hab] at this
    rcases Finset.mem_insert.mp this with rfl | h
    · exact haT hx
    · exact hbT ((Finset.mem_singleton.mp h) ▸ hx)
  have hf (e : E) (he : e ∈ cut G T) : e ∈ cut G D := by
    obtain ⟨a,b,ha,hb,hab⟩ := endpoints_of_cut G T he
    have haD := Finset.disjoint_left.mp hTD ha
    have hbS : b ∉ S := fun h => hn e b a h ha (by rwa [Finset.pair_comm])
    have hbD := (hcover b).resolve_left hbS |>.resolve_left hb
    exact cut_of_endpoints G D (by rwa [Finset.pair_comm]) hbD haD
  have hle : (cut G S ∪ cut G T).card ≤ (cut G D).card :=
    Finset.card_le_card (Finset.union_subset (fun e he => (hsplit e he).1) hf)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
    (fun e he => (hsplit e he).2))] at hle
  obtain ⟨s,hs⟩ := hS
  obtain ⟨t,ht⟩ := hT
  have hpS : S ≠ Finset.univ := fun h => Finset.disjoint_left.mp hST (h ▸ Finset.mem_univ t) ht
  have hpT : T ≠ Finset.univ := fun h => Finset.disjoint_left.mp hST hs (h ▸ Finset.mem_univ s)
  have hx := h3 S ⟨s,hs⟩ hpS
  have hy := h3 T ⟨t,ht⟩ hpT
  omega

theorem single_cut_card (u : V) : (cut G {u}).card = 3 := by
  have hs := local_double_count G ({u} : Finset V)
  have hz : inside G {u} = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro e he
    have hh := Finset.card_le_card ((mem_inside_iff_endpoints G).mp he)
    rw [G.loopless,Finset.card_singleton] at hh
    omega
  rw [hz,Finset.card_empty,Finset.card_singleton] at hs
  omega

theorem terminal_cut_card {u t : V} (hne : u ≠ t) {e : E}
    (he : G.ends e = {u,t}) : (cut G {u,t}).card = 4 := by
  have hs := local_double_count G ({u,t} : Finset V)
  have hz : inside G {u,t} = {e} := by
    ext f
    rw [mem_inside_iff_endpoints,Finset.mem_singleton]
    constructor
    · intro h
      apply G.simple
      rw [he]
      apply Finset.eq_of_subset_of_card_le h
      simp [hne,G.loopless]
    · rintro rfl
      rw [he]
  rw [hz,Finset.card_singleton,Finset.card_insert_of_not_mem (by simpa using hne),
    Finset.card_singleton] at hs
  omega

#print axioms cut_after_delete
#print axioms single_cut_card
#print axioms terminal_cut_card
end TIR2.V80
