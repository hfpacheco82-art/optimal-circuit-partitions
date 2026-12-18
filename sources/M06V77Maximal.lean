import M06V77Anchor

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V77

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem maximal_branching_support (r : V → ℝ)
    (someBranch : ∃ S, saturated G r S ∧ branches G S) :
    ∃ S, saturated G r S ∧ branches G S ∧
      ∀ T, saturated G r T → branches G T → S ⊆ T → T = S := by
  classical
  let D := (Finset.univ : Finset V).powerset.filter (fun S =>
    saturated G r S ∧ branches G S)
  obtain ⟨R,hR⟩ := someBranch
  have hn : D.Nonempty := ⟨R,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hR⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image D Finset.card hn
  refine ⟨S,(Finset.mem_filter.mp hS).2.1,(Finset.mem_filter.mp hS).2.2,?_⟩
  intro T ht hb hs
  have htD : T∈D := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),ht,hb⟩
  exact (Finset.eq_of_subset_of_card_le hs (hmax T htD)).symm

theorem maximal_anchor (r : V → ℝ)
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6) (total : ∑ v,r v = 1)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (some : ∃ S, saturated G r S ∧ branches G S) :
    ∃ v, ∀ T, saturated G r T → v ∈ T → deg G T v = 2 := by
  classical
  obtain ⟨S,hs,hb,hm⟩ := maximal_branching_support G r some
  obtain ⟨u,v,e,hu,hv,huv,hue,hve,hu3,hv2⟩ :=
    saturated_has_border_near_branch G r hr cap total budget S hs hb
  refine ⟨v,?_⟩
  intro T ht hvt
  have hmin : 2 ≤ deg G T v := ht.1.2.2 v hvt
  have hmax := deg_le_three G T v
  by_contra hn
  have hvT : deg G T v = 3 := by omega
  have htS : ¬ T ⊆ S := by
    intro htS
    have := deg_mono G htS v
    omega
  have hU : eligible G (S ∪ T) := union_eligible G S T hs.1 ht.1
    ⟨v,Finset.mem_inter.mpr ⟨hv,hvt⟩⟩
  have hI : (S ∩ T).Nonempty := ⟨v,Finset.mem_inter.mpr ⟨hv,hvt⟩⟩
  have hp : S ∪ T ≠ Finset.univ := by
    intro hp
    have hS := (saturated_complement_core G r hr cap total budget S hs.2.1 hs.2.2).1
    have hT := (saturated_complement_core G r hr cap total budget T ht.2.1 ht.2.2).1
    have hS' : (3:ℝ) ≤ (cut G S).card := by exact_mod_cast hS
    have hT' : (3:ℝ) ≤ (cut G T).card := by exact_mod_cast hT
    have hs' := hs.2.2
    have ht' := ht.2.2
    unfold cost at hs' ht'
    have hmass := (Finset.sum_union_inter :
      (∑ w ∈ S ∪ T,r w) + (∑ w ∈ S ∩ T,r w) = (∑ w ∈ S,r w)+(∑ w ∈ T,r w))
    rw [hp,total] at hmass
    have hpos : 0 < ∑ w∈S ∩ T,r w := Finset.sum_pos (fun w _ => hr w) hI
    linarith
  have hcu : 6 < cost G r (S ∪ T) := by
    have hb' : branches G (S ∪ T) := ⟨u,Finset.mem_union.mpr (Or.inl hu),by
      have hh := deg_mono G (S := S) (T := S ∪ T) Finset.subset_union_left u
      have hhh := deg_le_three G (S ∪ T) u
      omega⟩
    refine lt_of_le_of_ne (budget _ hU) ?_
    intro he
    have hUS := hm (S ∪ T) ⟨hU,hp,he.symm⟩ hb' Finset.subset_union_left
    exact htS (hUS ▸ Finset.subset_union_right)
  have hc := M06.V73.cost_inter_union G r S T
  rw [hs.2.2,ht.2.2] at hc
  have hCI : cost G r (S ∩ T) < 6 := by
    linarith [Nat.cast_nonneg (α := ℝ) (M06.V73.cross G S T).card]
  obtain ⟨hE,hC⟩ := cut_cost_small_forces_small_sparse G r hr budget (S ∩ T) hI hCI
  -- With a high right vertex, all ports of v that were in S stay in the overlap.
  have hdv : 2 ≤ deg G (S ∩ T) v := by
    rw [inter_deg_of_full_right G S T v hvT,hv2]
  have huT : u ∈ T := by
    have he := full_ports G T v hvT ((mem_ports G v e).mpr hve)
    exact (mem_inside_iff_endpoints G).mp he hue
  have hdu : 2 ≤ deg G (S ∩ T) u := by
    rw [Finset.inter_comm,inter_deg_of_full_right G T S u hu3]
    exact ht.1.2.2 u huT
  have hh := crowding_two_degree_two G (S ∩ T) u v huv hdu hdv
  omega

end M06.V77
