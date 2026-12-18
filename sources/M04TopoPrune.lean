import M04TopoNetwork
open scoped BigOperators
open TIR2.V57.Geometry
namespace TIR2.Amigo04.Topology
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

/-- Delete the unique retained edge of a leaf; all surviving edges are internal to
the new vertex set. The conclusion compares actual vertex and edge counts. -/
theorem prune_leaf (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S)
    {v : V} (hv : v∈S) (hd : subdegree G F v = 1) (r : V → ℚ) (hr : ∀ u, 0≤r u) :
    ∃ e ∈ F, F ∩ ports G v = {e} ∧ F.erase e ⊆ inside G (S.erase v) ∧
      (F.card:ℤ)-(S.card:ℤ) = ((F.erase e).card:ℤ)-((S.erase v).card:ℤ) ∧
      (∑ u ∈ S.erase v, degreePrice (r u) (subdegree G (F.erase e) u)) ≤
        ∑ u ∈ S, degreePrice (r u) (subdegree G F u) := by
  obtain ⟨e,he⟩ : ∃ e, F ∩ ports G v = {e} := Finset.card_eq_one.mp hd
  have heF : e∈F := by
    have hh : e ∈ F ∩ ports G v := by simp [he]
    exact (Finset.mem_inter.mp hh).1
  refine ⟨e,heF,he,?_,?_,?_⟩
  · intro j hj
    have hjF := Finset.mem_of_mem_erase hj
    have hsub := (mem_inside_iff_endpoints G).mp (hF hjF)
    apply (mem_inside_iff_endpoints G).mpr
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_,hsub hw⟩
    rintro rfl
    have hh : j ∈ F ∩ ports G w := Finset.mem_inter.mpr ⟨hjF,(mem_ports G w j).mpr hw⟩
    rw [he,Finset.mem_singleton] at hh
    exact (Finset.ne_of_mem_erase hj) hh
  · have h₁ := Finset.card_erase_add_one heF
    have h₂ := Finset.card_erase_add_one hv
    omega
  · calc
      _ ≤ ∑ u ∈ S.erase v, degreePrice (r u) (subdegree G F u) := by
        apply Finset.sum_le_sum
        intro u hu
        apply degreePrice_monotone _ (hr u)
        apply Finset.card_le_card
        intro j hj
        obtain ⟨hj,hp⟩ := Finset.mem_inter.mp hj
        exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hj,hp⟩
      _ = _ := by
        rw [← Finset.sum_erase_add _ _ hv]
        simp [degreePrice,hd]

def cutConnected (S : Finset V) (F : Finset E) : Prop :=
  ∀ U : Finset V, U ⊆ S → U.Nonempty → U ≠ S →
    ∃ e ∈ F, (U ∩ G.ends e).card=1

/-- Pruning a leaf from a connected component preserves connectedness, proved
directly by extending any proposed cut of the remaining vertices back over
the leaf. No assumptions about vertex labels or port enumeration are involved. -/
theorem prune_leaf_connected (S : Finset V) (F : Finset E) (_hF : F ⊆ inside G S)
    {v : V} (hv : v∈S) {e : E} (he : F ∩ ports G v = {e})
    (hconn : cutConnected G S F) : cutConnected G (S.erase v) (F.erase e) := by
  intro U hU hUne hne
  have hmem : e∈F ∩ ports G v := by rw [he]; simp
  have hev : v∈G.ends e := (mem_ports G v e).mp (Finset.mem_inter.mp hmem).2
  have hc : ((G.ends e).erase v).card=1 := by rw [Finset.card_erase_of_mem hev,G.loopless]
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
  have hend : G.ends e={v,w} := by rw [← Finset.insert_erase hev,hw]
  have hwv : w≠v := by
    have := Finset.not_mem_erase v (G.ends e)
    rw [hw] at this
    simpa [eq_comm] using this
  have hvU : v∉U := fun hm => (Finset.not_mem_erase v S) (hU hm)
  have hsub : U⊆S := fun x hx => Finset.mem_of_mem_erase (hU hx)
  let W := if w∈U then insert v U else U
  have hW : W⊆S := by
    unfold W
    split_ifs
    · exact Finset.insert_subset_iff.mpr ⟨hv,hsub⟩
    · exact hsub
  have hWU : U⊆W := by
    unfold W
    split_ifs
    · exact Finset.subset_insert _ _
    · exact fun _ h => h
  have hWne : W ≠ S := by
    by_cases hwU : w∈U
    · intro heq
      apply hne
      dsimp [W] at heq
      rw [if_pos hwU] at heq
      rw [← heq,Finset.erase_insert hvU]
    · intro heq
      dsimp [W] at heq
      rw [if_neg hwU] at heq
      exact hvU (heq ▸ hv)
  obtain ⟨j,hj,hcut⟩ := hconn W hW (hUne.mono hWU) hWne
  have hjne : j ≠ e := by
    intro hje
    rw [hje] at hcut
    by_cases hwU : w∈U
    · have hcont : G.ends e ⊆ W := by
        rw [hend]
        dsimp only [W]
        rw [if_pos hwU]
        exact Finset.insert_subset_iff.mpr
          ⟨by simp,Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hwU)⟩
      rw [Finset.inter_eq_right.mpr hcont,G.loopless] at hcut
      omega
    · have hdis : Disjoint W (G.ends e) := by
        rw [hend]
        simp [W,hwU,hvU]
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdis,Finset.card_empty] at hcut
      omega
  have hnjv : v∉G.ends j := by
    intro hvj
    apply hjne
    have h := Finset.mem_inter.mpr ⟨hj,(mem_ports G v j).mpr hvj⟩
    rwa [he,Finset.mem_singleton] at h
  have heq : U ∩ G.ends j = W ∩ G.ends j := by
    ext x
    by_cases hx : x∈G.ends j
    · have hxn : x≠v := fun h => hnjv (h ▸ hx)
      by_cases hwU : w∈U <;> simp [W,hwU,hx,hxn]
    · simp [hx]
  exact ⟨j,Finset.mem_erase.mpr ⟨hjne,hj⟩,by rw [heq]; exact hcut⟩

/-- At the level of graph counts, eliminating an isolated vertex preserves Euler
rank exactly if it removes one component. -/
theorem drop_isolate (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S)
    {v : V} (hv : v∈S) (hd : subdegree G F v=0) (r : V → ℚ) :
    F ⊆ inside G (S.erase v) ∧ (S.erase v).card+1=S.card ∧
      (∑ u ∈ S.erase v, degreePrice (r u) (subdegree G F u)) =
        ∑ u ∈ S, degreePrice (r u) (subdegree G F u) := by
  refine ⟨?_,Finset.card_erase_add_one hv,?_⟩
  · intro e he
    have hsub := (mem_inside_iff_endpoints G).mp (hF he)
    apply (mem_inside_iff_endpoints G).mpr
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_,hsub hw⟩
    rintro rfl
    have hh : e ∈ F ∩ ports G w := Finset.mem_inter.mpr ⟨he,(mem_ports G w e).mpr hw⟩
    exact (Finset.not_nonempty_empty (by simpa only [Finset.card_eq_zero.mp hd] using
      (show (F ∩ ports G w).Nonempty from ⟨e,hh⟩)))
  · rw [← Finset.sum_erase_add _ _ hv]
    simp [degreePrice,hd]

/-- Sum the component credit inequalities without assuming one component. -/
theorem sum_component_cost {I : Type*} [DecidableEq I] (components : Finset I)
    (e v : I → ℕ) (price : I → ℚ)
    (h : ∀ i∈components, (e i:ℚ)-(v i:ℚ)+1≤price i) :
    (↑(∑ i ∈ components, e i):ℚ)-(↑(∑ i ∈ components, v i):ℚ)+components.card
      ≤ ∑ i ∈ components, price i := by
  have hh := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,mul_one] at hh
  push_cast
  exact hh

theorem subdegree_mono (v : V) {F U : Finset E} (h : F⊆U) :
    subdegree G F v≤subdegree G U v := by
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_inter.mpr ⟨h (Finset.mem_inter.mp he).1,(Finset.mem_inter.mp he).2⟩

/-- Separator budget dominates the complete Euler rank of any nonempty connected
retained subgraph, not just of an already-pruned core. The induction is actual
leaf deletion; isolated singleton handling is explicit. -/
theorem v63_pruned_network_bound (r : V → ℚ) (hr : ∀ u, 0≤r u)
    (budget : ∀ U : Finset V, U.Nonempty → cutConnected G U (inside G U) →
      (∀ u∈U, 2≤subdegree G (inside G U) u) →
        1 ≤ (∑ u ∈ U, r u)+((cut G U).card:ℚ)/6)
    (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S) (hne : S.Nonempty)
    (hconn : cutConnected G S F) :
    (F.card:ℚ)-(S.card:ℚ)+1 ≤ ∑ u ∈ S, degreePrice (r u) (subdegree G F u) := by
  suffices L : ∀ n (S : Finset V) (F : Finset E), S.card=n → F ⊆ inside G S →
      S.Nonempty → cutConnected G S F →
      (F.card:ℚ)-(S.card:ℚ)+1 ≤ ∑ u ∈ S, degreePrice (r u) (subdegree G F u) by
    exact L S.card S F rfl hF hne hconn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U J hN hJ hUne hC
    by_cases hmin : ∀ u∈U, 2≤subdegree G J u
    · have hC' : cutConnected G U (inside G U) := by
        intro Z hZ hn hp
        obtain ⟨e,he,hcross⟩ := hC Z hZ hn hp
        exact ⟨e,hJ he,hcross⟩
      exact v63_network_component G U J hJ hmin r (budget U hUne hC'
        (fun u hu => (hmin u hu).trans (subdegree_mono G u hJ)))
    · push_neg at hmin
      obtain ⟨u,hu,hd⟩ := hmin
      have hh : subdegree G J u=0 ∨ subdegree G J u=1 := by omega
      rcases hh with h0|h1
      · have hU : U={u} := by
          by_contra hn
          obtain ⟨e,he,hce⟩ := hC {u} (Finset.singleton_subset_iff.mpr hu) (by simp) (Ne.symm hn)
          have huE : u∈G.ends e := by
            by_contra he0
            rw [Finset.singleton_inter_of_not_mem he0] at hce
            simp at hce
          have hin : e ∈ J ∩ ports G u := Finset.mem_inter.mpr ⟨he,(mem_ports G u e).mpr huE⟩
          have he0 : J ∩ ports G u = ∅ := Finset.card_eq_zero.mp h0
          rw [he0] at hin
          exact (Finset.not_mem_empty e) hin
        have hJE : J=∅ := by
          apply Finset.eq_of_subset_of_card_le _ (by simp)
          intro e he
          exfalso
          have hc := Finset.card_le_card ((mem_inside_iff_endpoints G).mp (hJ he))
          simp [hU,G.loopless] at hc
        simp [hU,hJE,degreePrice,subdegree]
      · obtain ⟨e,he,hunique,hs,hrank,hcost⟩ := prune_leaf G U J hJ hu h1 r hr
        have hsmall : (U.erase u).card < n := by
          rw [← hN]
          exact Finset.card_erase_lt_of_mem hu
        have hUne' : (U.erase u).Nonempty := by
          have hc := Finset.card_le_card ((mem_inside_iff_endpoints G).mp (hJ he))
          rw [G.loopless] at hc
          apply Finset.card_pos.mp
          have h := Finset.card_erase_add_one hu
          omega
        have hC' := prune_leaf_connected G U J hJ hu hunique hC
        have hv := ih _ hsmall (U.erase u) (J.erase e) rfl hs hUne' hC'
        have eQ : (J.card:ℚ)-(U.card:ℚ) = ((J.erase e).card:ℚ)-((U.erase u).card:ℚ) := by
          exact_mod_cast hrank
        rw [eQ]
        exact hv.trans hcost

end TIR2.Amigo04.Topology
