import M06CycleLabel

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.CycleLabel
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

theorem initial_path_four (S : Finset V) (hs : 4 ≤ S.card)
    (hco : cutConnected G S (inside G S)) (hd : ∀ v ∈ S, subdegree G (inside G S) v = 2) :
    ∃ a b c d : V, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∃ e f g : E, G.ends e = {a,b} ∧ G.ends f = {b,c} ∧ G.ends g = {c,d} := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b,hb,hba,e,he⟩ := start G S a (hd a ha)
  obtain ⟨c,hc,hca,hcb,f,hf⟩ := advance G S a b ha hb e he (hd b hb)
  obtain ⟨d,hD,hdb,hdc,g,hg⟩ := advance G S b c hb hc f hf (hd c hc)
  have hda : d ≠ a := by
    intro h
    subst d
    have H := closed_triangle G S a b c ha hb hc hba.symm hca.symm hcb.symm hco hd e f g he hf hg
    omega
  exact ⟨a,b,c,d,ha,hb,hc,hD,hba.symm,hca.symm,hda.symm,hcb.symm,hdb.symm,hdc.symm,e,f,g,he,hf,hg⟩

theorem label_four (S : Finset V) (hs : S.card = 4)
    (hco : cutConnected G S (inside G S)) (hd : ∀ v ∈ S, subdegree G (inside G S) v = 2) :
    ∃ (q : Fin 4 ↪ V) (edge : Fin 4 → E), S = Finset.univ.image q ∧
      ∀ i, G.ends (edge i) = {q i,q (i+1)} := by
  obtain ⟨a,b,c,d,ha,hb,hc,hD,hab,hac,had,hbc,hbd,hcd,e,f,g,he,hf,hg⟩ :=
    initial_path_four G S hs.ge hco hd
  have hn : ({a,b,c,d} : Finset V) = S := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,ha,hb,hc,hD]
    · rw [hs,Finset.card_insert_of_not_mem (by simp [hab,hac,had]),
        Finset.card_insert_of_not_mem (by simp [hbc,hbd]),Finset.card_pair hcd]
  obtain ⟨x,hx,hxc,hxd,h,hh⟩ := advance G S c d hc hD g hg (hd d hD)
  have hxb : x ≠ b := by
    intro H
    subst x
    have C := closed_triangle G S b c d hb hc hD hbc hbd hcd hco hd f g h hf hg hh
    omega
  have hxa : x = a := by
    rw [← hn] at hx
    simpa [hxb,hxc,hxd] using hx
  subst x
  let q : Fin 4 → V := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  let edge : Fin 4 → E := fun i => if i = 0 then e else if i = 1 then f else if i = 2 then g else h
  have hq : Function.Injective q := by
    intro i j H
    fin_cases i <;> fin_cases j <;> simp_all [q,hab,hac,had,hbc,hbd,hcd,
      hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
  refine ⟨⟨q,hq⟩,edge,?_,?_⟩
  · rw [← hn]
    ext x
    change x ∈ ({a,b,c,d} : Finset V) ↔ x ∈ Finset.univ.image q
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [q]
  · intro i
    fin_cases i
    · exact he
    · exact hf
    · exact hg
    · exact hh

theorem label_five (S : Finset V) (hs : S.card = 5)
    (hco : cutConnected G S (inside G S)) (hd : ∀ v ∈ S, subdegree G (inside G S) v = 2) :
    ∃ (q : Fin 5 ↪ V) (edge : Fin 5 → E), S = Finset.univ.image q ∧
      ∀ i, G.ends (edge i) = {q i,q (i+1)} := by
  obtain ⟨a,b,c,d,ha,hb,hc,hD,hab,hac,had,hbc,hbd,hcd,e,f,g,he,hf,hg⟩ :=
    initial_path_four G S (by omega) hco hd
  obtain ⟨x,hx,hxc,hxd,h,hh⟩ := advance G S c d hc hD g hg (hd d hD)
  have hxb : x ≠ b := by
    intro H
    subst x
    have C := closed_triangle G S b c d hb hc hD hbc hbd hcd hco hd f g h hf hg hh
    omega
  have hxa : x ≠ a := by
    intro H
    subst x
    have C := closed_square G S a b c d ha hb hc hD hab hac had hbc hbd hcd hco hd e f g h he hf hg hh
    omega
  have hn : ({a,b,c,d,x} : Finset V) = S := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,ha,hb,hc,hD,hx]
    · rw [hs,Finset.card_insert_of_not_mem (by simp [hab,hac,had,hxa.symm]),
        Finset.card_insert_of_not_mem (by simp [hbc,hbd,hxb.symm]),
        Finset.card_insert_of_not_mem (by simp [hcd,hxc.symm]),Finset.card_pair hxd.symm]
  obtain ⟨y,hy,hyd,hyx,j,hj⟩ := advance G S d x hD hx h hh (hd x hx)
  have hyc : y ≠ c := by
    intro H
    subst y
    have C := closed_triangle G S c d x hc hD hx hcd hxc.symm hxd.symm hco hd g h j hg hh hj
    omega
  have hyb : y ≠ b := by
    intro H
    subst y
    have C := closed_square G S b c d x hb hc hD hx hbc hbd hxb.symm hcd hxc.symm hxd.symm hco hd f g h j hf hg hh hj
    omega
  have hya : y = a := by
    rw [← hn] at hy
    simpa [hyb,hyc,hyd,hyx] using hy
  subst y
  let q : Fin 5 → V := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else x
  let edge : Fin 5 → E := fun i => if i = 0 then e else if i = 1 then f else if i = 2 then g else if i = 3 then h else j
  have hq : Function.Injective q := by
    intro i j H
    fin_cases i <;> fin_cases j <;> simp_all [q,hab,hac,had,hbc,hbd,hcd,hxa,hxb,hxc,hxd,
      hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm,hxa.symm,hxb.symm,hxc.symm,hxd.symm]
  refine ⟨⟨q,hq⟩,edge,?_,?_⟩
  · rw [← hn]
    ext w
    change w ∈ ({a,b,c,d,x} : Finset V) ↔ w ∈ Finset.univ.image q
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [q]
  · intro i
    fin_cases i
    · exact he
    · exact hf
    · exact hg
    · exact hh
    · exact hj

theorem label_short (S : Finset V) {n : ℕ} (size : n = 3 ∨ n = 4) (hs : S.card = n+1)
    (hco : cutConnected G S (inside G S)) (hd : ∀ v ∈ S, subdegree G (inside G S) v = 2) :
    ∃ (q : Fin (n+1) ↪ V) (edge : Fin (n+1) → E), S = Finset.univ.image q ∧
      ∀ i, G.ends (edge i) = {q i,q (i+1)} := by
  rcases size with rfl|rfl
  · exact label_four G S hs hco hd
  · exact label_five G S hs hco hd

#print axioms M06.CycleLabel.label_short
#print axioms M06.CycleLabel.label_four
#print axioms M06.CycleLabel.label_five
end M06.CycleLabel
