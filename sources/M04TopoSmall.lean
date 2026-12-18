import M04TopoNetwork

open scoped BigOperators
open TIR2.V57.Geometry
namespace TIR2.Amigo04.Topology
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

def others (F : Finset E) (v : V) : Finset (Finset V) :=
  (F ∩ ports G v).image (fun e => (G.ends e).erase v)

theorem others_card (F : Finset E) (v : V) :
    (others G F v).card=subdegree G F v := by
  apply Finset.card_image_of_injOn
  intro e he f hf h
  have he' : v ∈ G.ends e := (mem_ports G v e).mp (Finset.mem_inter.mp he).2
  have hf' : v ∈ G.ends f := (mem_ports G v f).mp (Finset.mem_inter.mp hf).2
  apply G.simple
  have hh := congrArg (insert v) h
  simpa only [Finset.insert_erase he',Finset.insert_erase hf'] using hh

theorem others_subset (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S) (v : V) :
    others G F v ⊆ (S.erase v).powersetCard 1 := by
  intro T hT
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨he,hv⟩ := Finset.mem_inter.mp he
  have hv := (mem_ports G v e).mp hv
  have he := (mem_inside_iff_endpoints G).mp (hF he)
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_,by rw [Finset.card_erase_of_mem hv,G.loopless]⟩
  intro w hw
  obtain ⟨hn,hw⟩ := Finset.mem_erase.mp hw
  exact Finset.mem_erase.mpr ⟨hn,he hw⟩

theorem subdegree_lt_component_card (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S)
    {v : V} (hv : v ∈ S) : subdegree G F v < S.card := by
  have h := Finset.card_le_card (others_subset G S F hF v)
  rw [others_card,Finset.card_powersetCard,Nat.choose_one_right,Finset.card_erase_of_mem hv] at h
  have hn := Finset.card_pos.mpr ⟨v,hv⟩
  omega

theorem high_adjacent_small (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S)
    (hS : S.card=4) {v w : V} (hv : v∈S) (hw : w∈S) (hn : v≠w)
    (hd : subdegree G F v=3) : ({v}:Finset V) ∈ others G F w := by
  have heq : others G F v = (S.erase v).powersetCard 1 := by
    refine Finset.eq_of_subset_of_card_le (others_subset G S F hF _) ?_
    rw [others_card,hd,Finset.card_powersetCard,Nat.choose_one_right,Finset.card_erase_of_mem hv,hS]
  have hw' : ({w}:Finset V) ∈ others G F v := by
    rw [heq]
    simp [Finset.mem_powersetCard,hw,Ne.symm hn]
  obtain ⟨e,he,hwe⟩ := Finset.mem_image.mp hw'
  obtain ⟨hf,hve⟩ := Finset.mem_inter.mp he
  have hve := (mem_ports G v e).mp hve
  have hend : G.ends e = {v,w} := by
    rw [← Finset.insert_erase hve,hwe]
  apply Finset.mem_image.mpr
  refine ⟨e,Finset.mem_inter.mpr ⟨hf,(mem_ports G w e).mpr ?_⟩,?_⟩
  · simp [hend]
  · rw [hend,Finset.erase_insert_of_ne hn]
    simp

theorem no_cut_if_all_high (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S)
    (hh : ∀ v∈S, subdegree G F v=3) :
    cut G S = ∅ := by
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro e he
  exfalso
  have hce : (S ∩ G.ends e).card=1 := by simpa [cut] using he
  have hpos : (S ∩ G.ends e).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := hpos
  obtain ⟨hv,hve⟩ := Finset.mem_inter.mp hv
  have h3 := hh v hv
  have eq : F ∩ ports G v = ports G v := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    change (ports G v).card ≤ subdegree G F v
    have hc : (ports G v).card=3 := G.cubic v
    rw [hc,h3]
  have hmem : e ∈ F ∩ ports G v := by rw [eq]; exact (mem_ports G v e).mpr hve
  have hin : (S ∩ G.ends e).card=2 := by simpa [inside] using hF (Finset.mem_inter.mp hmem).1
  omega

theorem no_three_high_on_four [Fintype V] (S : Finset V) (F : Finset E)
    (hF : F ⊆ inside G S) (hS : S.card=4) (hV : 4<Fintype.card V)
    (hconn : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → (cut G U).Nonempty) :
    (degClass G S F 3).card ≤ 2 := by
  classical
  by_contra hbad
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  have hp : S ≠ Finset.univ := by intro h; rw [h,Finset.card_univ] at hS; omega
  have hne := hconn S hn hp
  have hall : ∀ v∈S, subdegree G F v=3 := by
    intro w hw
    by_contra hn3
    have himg : (degClass G S F 3).image (fun v => ({v}:Finset V)) ⊆ others G F w := by
      intro A hA
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hv
      have hva : v ≠ w := fun he => hn3 (he ▸ hd)
      exact high_adjacent_small G S F hF hS hv hw hva hd
    have hl := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h),others_card] at hl
    have hc := subdegree_le_three G F w
    omega
  rw [no_cut_if_all_high G S F hF hall] at hne
  exact Finset.not_nonempty_empty hne

theorem v62_network_component_tetra (S : Finset V) (F : Finset E)
    (hF : F ⊆ inside G S) (hs : 2≤S.card) (hpos : ∀ v∈S, 0<subdegree G F v) :
    (F.card:ℚ)-(S.card:ℚ)+1 ≤
      ((degClass G S F 2).card:ℚ)/3+3*(degClass G S F 3).card/4 := by
  obtain ⟨hN,hD⟩ := degClass_ones_twos_threes G S F hpos
  have hsum := subgraph_handshake G S F hF
  have hsmall (q : ℕ) (hq : S.card≤q) : (degClass G S F q).card=0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro v hv
    exfalso
    obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hv
    have h := subdegree_lt_component_card G S F hF hv
    omega
  rw [hN]
  push_cast
  apply v62_rank_tetra _ _ _ _ (by omega) (by omega)
  · intro ht
    exact ⟨hsmall 2 (by omega),hsmall 3 (by omega)⟩
  · intro ht
    exact hsmall 3 (by omega)

theorem v62_network_component_cubic [Fintype V] (S : Finset V) (F : Finset E)
    (hF : F ⊆ inside G S) (hs : 2≤S.card) (hpos : ∀ v∈S, 0<subdegree G F v)
    (hV : 4<Fintype.card V)
    (hconn : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → (cut G U).Nonempty) :
    (F.card:ℚ)-(S.card:ℚ)+1 ≤
      ((degClass G S F 2).card:ℚ)/3+2*(degClass G S F 3).card/3 := by
  obtain ⟨hN,hD⟩ := degClass_ones_twos_threes G S F hpos
  have hsum := subgraph_handshake G S F hF
  have hsmall (q : ℕ) (hq : S.card≤q) : (degClass G S F q).card=0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro v hv
    exfalso
    obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hv
    have h := subdegree_lt_component_card G S F hF hv
    omega
  rw [hN]
  push_cast
  apply v62_rank_cubic _ _ _ _ (by omega) (by omega)
  · intro ht
    exact ⟨hsmall 2 (by omega),hsmall 3 (by omega)⟩
  · intro ht
    exact hsmall 3 (by omega)
  · intro ht
    exact no_three_high_on_four G S F hF (by omega) hV hconn

/-- The uniform cap r=1/6 is feasible on every induced minimum-degree-two
support in a simple connected cubic core with at least six vertices. -/
theorem v63_uniform_cap_admissible [Fintype V] (S : Finset V) (hne : S.Nonempty)
    (hdeg : ∀ v∈S, 2≤subdegree G (inside G S) v)
    (hV : 6≤Fintype.card V)
    (hconn : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → (cut G U).Nonempty) :
    6≤S.card+(cut G S).card := by
  by_cases hn : 6≤S.card
  · omega
  obtain ⟨v,hv⟩ := hne
  have hp := subdegree_lt_component_card G S (inside G S) (by intro e he; exact he) hv
  have h2 := hdeg v hv
  have h3 : 3≤S.card := by omega
  have hrow := local_double_count G S
  by_cases h4 : S.card=4
  · have hB := no_three_high_on_four G S (inside G S) (by intro e he; exact he) h4 (by omega) hconn
    obtain ⟨hN,hS⟩ := degClass_ones_twos_threes G S (inside G S) (fun u hu => by
      have := hdeg u hu
      omega)
    have hZ : (degClass G S (inside G S) 1).card=0 := by
      rw [Finset.card_eq_zero]
      apply Finset.eq_of_subset_of_card_le _ (by simp)
      intro u hu
      exfalso
      obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hu
      have := hdeg u hu
      omega
    have hh := subgraph_handshake G S (inside G S) (by intro e he; exact he)
    omega
  · by_cases h5 : S.card=5
    · omega
    · have h3' : S.card=3 := by omega
      have hd' (u : V) (hu : u∈S) : subdegree G (inside G S) u=2 := by
        have h := subdegree_lt_component_card G S (inside G S) (by intro e he; exact he) hu
        have := hdeg u hu
        omega
      have hh := subgraph_handshake G S (inside G S) (by intro e he; exact he)
      rw [Finset.sum_congr rfl hd'] at hh
      simp only [Finset.sum_const,smul_eq_mul] at hh
      omega

end TIR2.Amigo04.Topology
