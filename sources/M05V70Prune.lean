import M05V70Topology
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem subdegree_edge_erase (F : Finset E) (e : E) (v : V)
    (he : e ∈ F) : subdegree G (F.erase e) v =
    subdegree G F v - (if v ∈ G.ends e then 1 else 0) := by
  unfold subdegree
  by_cases h : v ∈ G.ends e
  · rw [if_pos h]
    have H : F.erase e ∩ ports G v = (F ∩ ports G v).erase e := by
      ext a; simp [and_left_comm]
    rw [H,Finset.card_erase_of_mem]
    exact Finset.mem_inter.mpr ⟨he,(mem_ports G v e).mpr h⟩
  · rw [if_neg h,Nat.sub_zero]
    congr 1
    ext a
    simp only [Finset.mem_inter,Finset.mem_erase,mem_ports]
    constructor
    · tauto
    · rintro ⟨hF,hp⟩
      exact ⟨⟨fun hEq => h (hEq ▸ hp),hF⟩,hp⟩

theorem leaf_neighbor_large (S : Finset V) (F : Finset E)
    (hconn : cutConnected G S F) (hS : 2 < S.card)
    (hF : F ⊆ inside G S) (e : E) (heF : e ∈ F) {v w : V} (hne : v ≠ w)
    (he : G.ends e = {v,w}) (hv : F ∩ ports G v = {e}) :
    2 ≤ subdegree G F w := by
  have heS := (mem_inside_iff_endpoints G).mp (hF heF)
  have hew : e∈ F ∩ ports G w := Finset.mem_inter.mpr ⟨heF,(mem_ports G w e).mpr (by simp [he])⟩
  have hpos := Finset.card_pos.mpr (show (F ∩ ports G w).Nonempty from ⟨e,hew⟩)
  by_contra hb
  have hcard : (F ∩ ports G w).card = 1 := by unfold subdegree at hb; omega
  obtain ⟨e',h'⟩ := Finset.card_eq_one.mp hcard
  have heq : e = e' := by simpa [h'] using hew
  have hww : F ∩ ports G w = {e} := by rwa [heq]
  have hU : ({v,w} : Finset V) ⊆ S := by simpa [he] using heS
  have hUS : ({v,w} : Finset V) ≠ S := by intro hh; rw [← hh,Finset.card_pair hne] at hS; omega
  obtain ⟨j,hj,hcut⟩ := hconn {v,w} hU (by simp) hUS
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hcut
  have hxx : x ∈ ({v,w} : Finset V) ∩ G.ends j := by simp [hx]
  obtain ⟨hx₀,hx₁⟩ := Finset.mem_inter.mp hxx
  have H := Finset.mem_inter.mpr ⟨hj,(mem_ports G x j).mpr hx₁⟩
  have HH : x = v ∨ x = w := by simpa using hx₀
  rcases HH with rfl|rfl
  · rw [hv,Finset.mem_singleton] at H
    rw [H,he,Finset.inter_self,Finset.card_pair hne] at hcut
    omega
  · rw [hww,Finset.mem_singleton] at H
    rw [H,he,Finset.inter_self,Finset.card_pair hne] at hcut
    omega

/-- Deleting a leaf of a connected graph with more than two vertices strictly
lowers its direct price and preserves incidence and connectedness. -/
theorem prune_strict_direct (r : V → ℚ) (hr : ∀ v, 0 ≤ r v)
    (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S)
    (hconn : cutConnected G S F) (hS : 2 < S.card)
    (hpos : ∀ v ∈ S, 0 < subdegree G F v)
    {v : V} (hv : v ∈ S) (hd : subdegree G F v=1) :
    ∃ e ∈ F,
      F.erase e ⊆ inside G (S.erase v) ∧ cutConnected G (S.erase v) (F.erase e) ∧
      (∀ u ∈ S.erase v, 0 < subdegree G (F.erase e) u) ∧
      directSupportPrice G r (S.erase v) (F.erase e) <
        directSupportPrice G r S F := by
  classical
  obtain ⟨e,he,hvE,hsub,hshift,_⟩ := prune_leaf G S F hF hv hd r hr
  have heV : v ∈ G.ends e := by
    have H : e ∈ F ∩ ports G v := by simp [hvE]
    exact (mem_ports G v e).mp (Finset.mem_inter.mp H).2
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (show ((G.ends e).erase v).card=1 by
    rw [Finset.card_erase_of_mem heV,G.loopless])
  have hew : G.ends e = {v,w} := by rw [← Finset.insert_erase heV,hw]
  have hne : v ≠ w := by
    have h := Finset.not_mem_erase v (G.ends e)
    rwa [hw,Finset.mem_singleton] at h
  have hwS : w ∈ S := (mem_inside_iff_endpoints G).mp (hF he) (by simp [hew])
  have hw₂ := leaf_neighbor_large G S F hconn hS hF e he hne hew hvE
  have hp (u : V) (hu : u ∈ S.erase v) : 0 < subdegree G (F.erase e) u := by
    obtain ⟨huv,huS⟩ := Finset.mem_erase.mp hu
    by_cases huw : u=w
    · subst u
      rw [subdegree_edge_erase G F e w he,if_pos (by simp [hew])]
      omega
    · have hnot : u ∉ G.ends e := by simp [hew,huv,huw]
      rw [subdegree_edge_erase G F e u he,if_neg hnot,Nat.sub_zero]
      exact hpos u huS
  refine ⟨e,he,hsub,prune_leaf_connected G S F hF hv hvE hconn,hp,?_⟩
  rw [direct_support_shift G r _ _ hsub hp,direct_support_shift G r S F hF hpos]
  have hD (u : V) (_ : u ∈ S.erase v) :
      degreePrice (r u) (subdegree G (F.erase e) u) ≤ degreePrice (r u) (subdegree G F u) :=
    degreePrice_monotone _ (hr u) (subdegree_mono G u (Finset.erase_subset _ _))
  have hW : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hne.symm,hwS⟩
  have hW' : degreePrice (r w) (subdegree G (F.erase e) w) <
      degreePrice (r w) (subdegree G F w) := by
    rw [subdegree_edge_erase G F e w he,if_pos (by simp [hew])]
    have hmax := subdegree_le_three G F w
    rcases (show subdegree G F w=2 ∨ subdegree G F w=3 by omega) with hh|hh <;>
      rw [hh] <;> norm_num [degreePrice] <;> linarith [hr w]
  have hl := Finset.sum_lt_sum hD ⟨w,hW,hW'⟩
  have hs : (∑ u ∈ S.erase v, degreePrice (r u) (subdegree G F u)) =
      ∑ u ∈ S, degreePrice (r u) (subdegree G F u) := by
    rw [← Finset.sum_erase_add _ _ hv]
    simp [hd,degreePrice]
  rw [hs] at hl
  have hQ : (F.card:ℚ)-(S.card:ℚ) = ((F.erase e).card:ℚ)-((S.erase v).card:ℚ) := by
    exact_mod_cast hshift
  linarith

theorem tight_no_leaf_large (r : V → ℚ) (hr : ∀ v, 0 ≤ r v) (hb : geomBudget G r)
    (S : Finset V) (F : Finset E) (hf : F ⊆ inside G S) (hc : cutConnected G S F)
    (hS : 2 < S.card) (hpos : ∀ v∈S, 0 < subdegree G F v)
    (hprice : directSupportPrice G r S F ≤ 1) :
    ∀ v∈S, 2 ≤ subdegree G F v := by
  intro v hv
  by_contra hn
  have hd : subdegree G F v = 1 := by have := hpos v hv; omega
  obtain ⟨e,he,hsub,hpr,hp,hstrict⟩ := prune_strict_direct G r hr S F hf hc hS hpos hv hd
  have hnn : (S.erase v).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hv
    omega)
  have H := direct_budget_sufficient G r hr hb (S.erase v) (F.erase e) hsub hnn hpr hp
  linarith

end TIR2.Amigo05.V70
