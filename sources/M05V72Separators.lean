import M05V72Core
import M04V64Geometry

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace M05.Core

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem cut_compl (S : Finset V) : cut G Sᶜ = cut G S := by
  ext e
  have he : G.ends e \ S = Sᶜ ∩ G.ends e := by
    ext x
    simp [and_comm]
  have hh := Finset.card_inter_add_card_sdiff (G.ends e) S
  rw [he,Finset.inter_comm (G.ends e) S,G.loopless] at hh
  simp only [cut,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem budget_complement (r : V → ℝ) (total : ∑ v, r v = 1)
    (S : Finset V) (sat : cost G r S = 6) :
    6 * (∑ v ∈ Sᶜ, r v) = (cut G S).card := by
  have H := Finset.sum_add_sum_compl S r
  unfold cost at sat
  linarith

theorem saturated_complement_core (r : V → ℝ)
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6) (total : ∑ v, r v = 1)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (S : Finset V) (hp : S ≠ Finset.univ) (hs : cost G r S = 6) :
    3 ≤ (cut G S).card ∧
      ((cut G S).card = 3 → eligible G Sᶜ ∧ cost G r Sᶜ = 6) := by
  have hn : Sᶜ.Nonempty := by
    change (Finset.univ \ S).Nonempty
    apply Finset.sdiff_nonempty.mpr
    intro h
    exact hp (Finset.Subset.antisymm (Finset.subset_univ _) h)
  have hm := budget_complement G r total S hs
  have hc : cost G r Sᶜ = 2*(cut G S).card := by
    unfold cost
    rw [cut_compl G,hm]
    ring
  have hlim : 6 * (∑ v ∈ Sᶜ,r v) ≤ (Sᶜ.card : ℝ) := by
    have H := Finset.sum_le_sum (s := Sᶜ) (fun v _ => cap v)
    simp only [Finset.sum_const,nsmul_eq_mul] at H
    linarith
  have hcap : (cut G S).card ≤ Sᶜ.card := by
    rw [hm] at hlim
    exact_mod_cast hlim
  have hd : Sᶜ.card ≤ (inside G Sᶜ).card := by
    have H := local_double_count G Sᶜ
    rw [cut_compl G] at H
    omega
  obtain ⟨U,hu,hE,_,hcost⟩ := connected_core_or_whole G r hr Sᶜ hn hd
  have h6 := budget U hE
  have hcmin : (6 : ℝ) ≤ 2*(cut G S).card := by
    rcases hcost with rfl|hh <;> linarith
  have hNat : 3 ≤ (cut G S).card := by
    have hq : (3 : ℝ) ≤ (cut G S).card := by linarith
    exact_mod_cast hq
  refine ⟨hNat,fun h3 => ?_⟩
  have fc : cost G r Sᶜ = 6 := by rw [hc,h3]; norm_num
  rcases hcost with rfl|hbad
  · exact ⟨hE,fc⟩
  · linarith

theorem boundary_as_degree_two (S : Finset V) (hS : eligible G S) :
    (cut G S).card = (degClass G S (inside G S) 2).card := by
  have H := local_double_count G S
  have hs := subgraph_handshake G S (inside G S) (Finset.Subset.refl _)
  have hc := degClass_ones_twos_threes G S (inside G S) (fun v hv => by
    have := hS.2.2 v hv; omega)
  have h0 : degClass G S (inside G S) 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro v hv
    simp only [degClass,Finset.mem_filter] at hv
    have hh := hS.2.2 v hv.1
    omega
  rw [h0,Finset.card_empty] at hc
  omega

theorem boundary_paid_at_max_only (r : V → ℝ)
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6) (total : ∑ v, r v = 1)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (S : Finset V) (hp : S ≠ Finset.univ) (hS : eligible G S) (hs : cost G r S = 6)
    (paid : ∀ v ∈ degClass G S (inside G S) 2, r v = 1/6) :
    S.card = 3 ∧ (inside G S).card = 3 ∧ (cut G S).card = 3 := by
  let B := degClass G S (inside G S) 2
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hcb : (cut G S).card = B.card := boundary_as_degree_two G S hS
  have hB : ∑ v ∈ B, r v = (B.card : ℝ) / 6 := by
    rw [Finset.sum_congr rfl paid,Finset.sum_const,nsmul_eq_mul]
    ring
  have hD : 0 ≤ ∑ v ∈ S \ B, r v := Finset.sum_nonneg (fun v _ => (hr v).le)
  have hsum := Finset.sum_sdiff (f := r) hBS
  obtain ⟨hmin,_⟩ := saturated_complement_core G r hr cap total budget S hp hs
  have h3 : 3 ≤ B.card := hcb ▸ hmin
  have h3R : (3 : ℝ) ≤ B.card := by exact_mod_cast h3
  unfold cost at hs
  rw [hcb] at hs
  have hz : ∑ v ∈ S \ B, r v = 0 := by linarith
  have hb : (B.card : ℝ) = 3 := by linarith
  have hbn : B.card = 3 := by exact_mod_cast hb
  have hBE : S \ B = ∅ := by
    by_contra hn
    have H := Finset.sum_pos (fun v _ => hr v) (Finset.nonempty_iff_ne_empty.mpr hn)
    linarith
  have hcard : S.card = 3 := by
    have H := Finset.card_sdiff_add_card_eq_card hBS
    rw [hBE,Finset.card_empty,hbn] at H
    omega
  have hc : (cut G S).card = 3 := hcb.trans hbn
  have H := local_double_count G S
  exact ⟨hcard,by omega,hc⟩

end M05.Core
