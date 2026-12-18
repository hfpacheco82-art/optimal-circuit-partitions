import M06V73Intersections
import M05V72TriangleBridge

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V77

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

def deg (S : Finset V) (v : V) := subdegree G (inside G S) v

def saturated (r : V → ℝ) (S : Finset V) : Prop :=
  eligible G S ∧ S ≠ Finset.univ ∧ cost G r S = 6

def branches (S : Finset V) : Prop := ∃ v ∈ S, deg G S v = 3

theorem deg_mono {S T : Finset V} (h : S ⊆ T) (v : V) : deg G S v ≤ deg G T v :=
  subdegree_mono G v (internal_mono G h)

theorem deg_le_three (S : Finset V) (v : V) : deg G S v ≤ 3 :=
  subdegree_le_three G (inside G S) v

theorem full_ports (S : Finset V) (v : V) (h : deg G S v = 3) :
    ports G v ⊆ inside G S := by
  have he : inside G S ∩ ports G v = ports G v := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    change (ports G v).card ≤ deg G S v
    rw [h]; exact (G.cubic v).le
  intro e he'
  have he'' : e ∈ inside G S ∩ ports G v := he.symm ▸ he'
  exact (Finset.mem_inter.mp he'').1

theorem inter_inside (S T : Finset V) : inside G (S ∩ T) = inside G S ∩ inside G T := by
  ext e
  simp only [Finset.mem_inter,mem_inside_iff_endpoints]
  exact ⟨fun h => ⟨h.trans Finset.inter_subset_left,h.trans Finset.inter_subset_right⟩,
    fun h => Finset.subset_inter h.1 h.2⟩

theorem inter_deg_of_full_right (S T : Finset V) (v : V) (h : deg G T v = 3) :
    deg G (S ∩ T) v = deg G S v := by
  unfold deg subdegree
  rw [inter_inside]
  congr 1
  ext e
  simp only [Finset.mem_inter]
  exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,
    fun hz => ⟨⟨hz.1,full_ports G T v h hz.2⟩,hz.2⟩⟩

theorem union_eligible (S T : Finset V) (hs : eligible G S) (ht : eligible G T)
    (overlap : (S ∩ T).Nonempty) : eligible G (S ∪ T) := by
  refine ⟨hs.1.mono Finset.subset_union_left, ?_, ?_⟩
  · intro A hAU hn hp
    by_contra hnE
    push_neg at hnE
    have cannot_split (W : Finset V) (hwE : eligible G W) (hw : W ⊆ S ∪ T) :
        Disjoint A W ∨ W ⊆ A := by
      by_cases h : (A ∩ W).Nonempty
      · right
        by_contra hpW
        have hnW : A ∩ W ≠ W := fun he => hpW (he ▸ Finset.inter_subset_left)
        obtain ⟨e,he,hcross⟩ := hwE.2.1 (A ∩ W) Finset.inter_subset_right h hnW
        have heW := (mem_inside_iff_endpoints G).mp he
        have hI : (A ∩ W) ∩ G.ends e = A ∩ G.ends e := by
          ext x; simp only [Finset.mem_inter]
          exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,heW hx.2⟩,hx.2⟩⟩
        rw [hI] at hcross
        exact hnE e (internal_mono G hw he) hcross
      · left
        exact Finset.disjoint_left.mpr fun x hx hxW => h ⟨x,Finset.mem_inter.mpr ⟨hx,hxW⟩⟩
    obtain ⟨x,hx⟩ := overlap
    obtain ⟨hxS,hxT⟩ := Finset.mem_inter.mp hx
    rcases cannot_split S hs Finset.subset_union_left with hS|hS <;>
      rcases cannot_split T ht Finset.subset_union_right with hT|hT
    · obtain ⟨y,hy⟩ := hn
      rcases Finset.mem_union.mp (hAU hy) with hh|hh
      · exact Finset.disjoint_left.mp hS hy hh
      · exact Finset.disjoint_left.mp hT hy hh
    · exact Finset.disjoint_left.mp hS (hT hxT) hxS
    · exact Finset.disjoint_left.mp hT (hS hxS) hxT
    · exact hp (Finset.Subset.antisymm hAU (Finset.union_subset hS hT))
  · intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact (hs.2.2 v h).trans (deg_mono G Finset.subset_union_left v)
    · exact (ht.2.2 v h).trans (deg_mono G Finset.subset_union_right v)

theorem saturated_has_border_near_branch (r : V → ℝ)
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6) (total : ∑ v,r v = 1)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (S : Finset V) (hs : saturated G r S) (hb : branches G S) :
    ∃ u v e, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ u ∈ G.ends e ∧ v ∈ G.ends e ∧
      deg G S u = 3 ∧ deg G S v = 2 := by
  let D := S.filter (fun v => deg G S v = 3)
  have hD : D ⊆ S := Finset.filter_subset _ _
  obtain ⟨w,hw,hw3⟩ := hb
  have hn : D.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw,hw3⟩⟩
  have hp : D ≠ S := by
    intro he
    have all : ∀ v∈S, subdegree G (inside G S) v = 3 := by
      intro v hv
      have hh : v ∈ D := he.symm ▸ hv
      exact (Finset.mem_filter.mp hh).2
    have hc := no_cut_if_all_high G S (inside G S) (Finset.Subset.refl _) all
    have H := (saturated_complement_core G r hr cap total budget S hs.2.1 hs.2.2).1
    rw [hc,Finset.card_empty] at H
    omega
  obtain ⟨e,he,hc⟩ := hs.1.2.1 D hD hn hp
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hc
  have hu' : u ∈ D ∩ G.ends e := by rw [hu]; simp
  obtain ⟨huD,hue⟩ := Finset.mem_inter.mp hu'
  have hS := (mem_inside_iff_endpoints G).mp he
  have hrest := Finset.card_erase_of_mem hue
  rw [G.loopless] at hrest
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hrest
  have hv' : v ∈ (G.ends e).erase u := by rw [hv]; simp
  obtain ⟨hne,hve⟩ := Finset.mem_erase.mp hv'
  have hnv : v ∉ D := by
    intro vv
    have hi : v ∈ D ∩ G.ends e := Finset.mem_inter.mpr ⟨vv,hve⟩
    rw [hu,Finset.mem_singleton] at hi
    exact hne hi
  have h2 := hs.1.2.2 v (hS hve)
  have h3 := deg_le_three G S v
  have hneq : deg G S v ≠ 3 := fun h => hnv (Finset.mem_filter.mpr ⟨hS hve,h⟩)
  exact ⟨u,v,e,hS hue,hS hve,Ne.symm hne,hue,hve,(Finset.mem_filter.mp huD).2,by
    change 2 ≤ deg G S v at h2
    omega⟩

theorem crowding_two_degree_two (S : Finset V) (u v : V) (hne : u ≠ v)
    (hu : 2 ≤ deg G S u) (hv : 2 ≤ deg G S v) : 3 ≤ (inside G S).card := by
  let A := inside G S ∩ ports G u
  let B := inside G S ∩ ports G v
  have hA : 2 ≤ A.card := hu
  have hB : 2 ≤ B.card := hv
  have hAB : (A ∩ B).card ≤ 1 := by
    have inc : A ∩ B ⊆ ports G u ∩ ports G v := by
      intro e he
      simp only [A,B,Finset.mem_inter] at he ⊢
      exact ⟨he.1.2,he.2.2⟩
    exact (Finset.card_le_card inc).trans (cubicPorts_simple G hne)
  have hU : (A ∪ B).card ≤ (inside G S).card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hI := Finset.card_union_add_card_inter A B
  omega

theorem cut_cost_small_forces_small_sparse (r : V → ℝ)
    (hr : ∀ v, 0 < r v) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (I : Finset V) (hn : I.Nonempty) (hc : cost G r I < 6) :
    (inside G I).card < I.card ∧ I.card ≤ 3 := by
  have hSparse : (inside G I).card < I.card := by
    by_contra hd
    obtain ⟨U,_,hu,_,hcost⟩ := connected_core_or_whole G r hr I hn (by omega)
    have hB := budget U hu
    rcases hcost with rfl|hs <;> linarith
  have hpos : 0 < ∑ v ∈ I,r v := Finset.sum_pos (fun v _ => hr v) hn
  have hcut : (cut G I).card < 6 := by
    have H : ((cut G I).card : ℝ) < 6 := by unfold cost at hc; linarith
    exact_mod_cast H
  have hd := local_double_count G I
  exact ⟨hSparse, by omega⟩

end M06.V77
