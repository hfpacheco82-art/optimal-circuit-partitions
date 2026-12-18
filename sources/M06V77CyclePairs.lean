import M06V77Balance

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V77

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem cycle_subset_leaf (S I : Finset V) (hs : eligible G S)
    (degree : ∀ v∈S, deg G S v=2)
    (hsub : I ⊆ S) (hn : I.Nonempty) (hp : I≠S) :
    ∃ v∈I, deg G I v≤1 := by
  obtain ⟨e,he,hcross⟩ := hs.2.1 I hsub hn hp
  have hnI : (I ∩ G.ends e).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := hnI
  obtain ⟨hvi,hve⟩ := Finset.mem_inter.mp hv
  have hnot : e∉inside G I := by
    intro h
    have H := (Finset.mem_filter.mp h).2
    omega
  have hkeep : e ∈ inside G S ∩ ports G v := Finset.mem_inter.mpr ⟨he,(mem_ports G v e).mpr hve⟩
  have hL : inside G I ∩ ports G v ⊂ inside G S ∩ ports G v := by
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_inter (internal_mono G hsub) (Finset.Subset.refl _),?_⟩
    intro h
    exact hnot (Finset.mem_inter.mp (h.symm ▸ hkeep)).1
  have hcard := Finset.card_lt_card hL
  change deg G I v < deg G S v at hcard
  exact ⟨v,hvi,by have := degree v (hsub hvi); omega⟩

theorem cycle_eligible_subset_eq (S I : Finset V) (hs : eligible G S)
    (degree : ∀ v∈S, deg G S v=2) (hsub : I ⊆ S) (hI : eligible G I) :
    I=S := by
  by_contra hp
  obtain ⟨v,hv,hd⟩ := cycle_subset_leaf G S I hs degree hsub hI.1 hp
  have hmin : 2 ≤ deg G I v := hI.2.2 v hv
  omega

theorem inter_degree_positive (S T : Finset V) (hs : eligible G S) (ht : eligible G T)
    {v : V} (hv : v∈S∩T) : 1 ≤ deg G (S∩T) v := by
  have hs2 : 2 ≤ deg G S v := hs.2.2 v (Finset.mem_inter.mp hv).1
  have ht2 : 2 ≤ deg G T v := ht.2.2 v (Finset.mem_inter.mp hv).2
  let A := inside G S ∩ ports G v
  let B := inside G T ∩ ports G v
  have hU : (A∪B).card ≤ (ports G v).card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hc : (ports G v).card=3 := G.cubic v
  have hi := Finset.card_union_add_card_inter A B
  have he : inside G (S∩T) ∩ ports G v = A∩B := by
    rw [inter_inside]
    ext e
    simp only [A,B,Finset.mem_inter]
    tauto
  have hiA : 2≤A.card := hs2
  have hiB : 2≤B.card := ht2
  change 1 ≤ (inside G (S∩T) ∩ ports G v).card
  rw [he]
  omega

theorem positive_cycle_pair (r : V → ℝ) (hr : ∀ v,0<r v)
    (budget : ∀ U,eligible G U → 6≤cost G r U)
    (S T : Finset V) (hs : saturated G r S) (ht : saturated G r T)
    (hsd : ∀ v ∈ S, deg G S v=2) (htd : ∀ v∈T, deg G T v=2)
    (hne : S≠T) (hI : (S∩T).Nonempty) :
    ((((S∩T).card=2 ∧ (inside G (S∩T)).card=1) ∨
     ((S∩T).card=3 ∧ (inside G (S∩T)).card=2)) ∧ M06.V73.cross G S T=∅) := by
  have hp : S ∩ T ≠ S := by
    intro he
    have hsub : S ⊆ T := he ▸ Finset.inter_subset_right
    exact hne (cycle_eligible_subset_eq G T S ht.1 htd hsub hs.1)
  obtain ⟨v,hv,hv1⟩ := cycle_subset_leaf G S (S∩T) hs.1 hsd Finset.inter_subset_left hI hp
  have hv0 := inter_degree_positive G S T hs.1 ht.1 hv
  have hD : subdegree G (inside G (S∩T)) v=1 := by
    change deg G (S∩T) v=1
    omega
  exact M06.V73.pair_intersection G r hr budget S T v hv hD hs.2.2 ht.2.2
    (budget _ (union_eligible G S T hs.1 ht.1 hI))

end M06.V77
