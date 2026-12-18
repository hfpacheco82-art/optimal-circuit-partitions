import M05V72Separators
import M04TopoSmall

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace M05.Core

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem eligible_card_ge (S : Finset V) (hs : eligible G S) : 3 ≤ S.card := by
  obtain ⟨v,hv⟩ := hs.1
  have h1 := hs.2.2 v hv
  have h2 := subdegree_lt_component_card G S (inside G S) (Finset.Subset.refl _) hv
  omega

theorem no_singleton_intersection (S A : Finset V) (hs : eligible G S) (hA : eligible G A) :
    (S ∩ A).card ≠ 1 := by
  intro hi
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hi
  have h0 : v ∈ S ∩ A := by rw [hv]; simp
  have hS0 := hs.2.2 v (Finset.mem_inter.mp h0).1
  have hA0 := hA.2.2 v (Finset.mem_inter.mp h0).2
  have hd : Disjoint (inside G S ∩ ports G v) (inside G A ∩ ports G v) := by
    apply Finset.disjoint_left.mpr
    intro e he1 he2
    have H : G.ends e ⊆ S ∩ A := Finset.subset_inter
      ((mem_inside_iff_endpoints G).mp (Finset.mem_inter.mp he1).1)
      ((mem_inside_iff_endpoints G).mp (Finset.mem_inter.mp he2).1)
    have hc := Finset.card_le_card H
    rw [G.loopless,hi] at hc
    omega
  have hsub : (inside G S ∩ ports G v) ∪ (inside G A ∩ ports G v) ⊆ ports G v :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hcard
  change subdegree G (inside G S) v + subdegree G (inside G A) v ≤ _ at hcard
  have hp := G.cubic v
  change (ports G v).card = 3 at hp
  omega

theorem triangle_max (r : V → ℝ) (cap : ∀ v, r v ≤ 1/6)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (A : Finset V) (hA : eligible G A) (ha : A.card = 3) (he : (inside G A).card = 3) :
    ∀ v ∈ A, r v = 1/6 := by
  intro v hv
  have hc : (cut G A).card = 3 := M04.Geometry.triangle_boundary G ha he
  have hb := budget A hA
  unfold cost at hb
  rw [hc] at hb
  have hrem := Finset.sum_le_sum (s := A.erase v) (fun u _ => cap u)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hv,ha] at hrem
  have hsplit := Finset.sum_erase_add (f := r) A hv
  norm_num at hb hrem
  linarith [cap v]

theorem triangle_indivisible (r : V → ℝ) (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v, r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (S A : Finset V) (hp : S ≠ Finset.univ) (hs : eligible G S) (sat : cost G r S = 6)
    (hA : eligible G A) (ha : A.card = 3) (he : (inside G A).card = 3) :
    A ⊆ S ∨ Disjoint A S := by
  classical
  have hcard := Finset.card_le_card (Finset.inter_subset_right : S ∩ A ⊆ A)
  rw [ha] at hcard
  have hne1 := no_singleton_intersection G S A hs hA
  have hne2 : (S ∩ A).card ≠ 2 := by
    intro h2
    let B := S ∩ A
    have hBs : B ⊆ S := Finset.inter_subset_left
    have hba : B ⊆ A := Finset.inter_subset_right
    have hb2 : B.card = 2 := h2
    have hS3 := eligible_card_ge G S hs
    have hdiff : (S \ B).Nonempty := Finset.sdiff_nonempty.mpr (by
      intro hh
      have := Finset.card_le_card hh
      omega)
    have hpos := Finset.sum_pos (fun v _ => hr v) hdiff
    have hmax := triangle_max G r cap budget A hA ha he
    have hbmass : ∑ v ∈ B, r v = (1 : ℝ)/3 := by
      rw [Finset.sum_congr rfl (fun v hv => hmax v (hba hv)),Finset.sum_const,nsmul_eq_mul,hb2]
      norm_num
    have hsplit := Finset.sum_sdiff (f := r) hBs
    have hcut : (cut G S).card < 4 := by
      unfold cost at sat
      have hk : ((cut G S).card : ℝ) < 4 := by linarith
      exact_mod_cast hk
    obtain ⟨hc3,hcomp⟩ := saturated_complement_core G r hr cap total budget S hp sat
    have hc : (cut G S).card = 3 := by omega
    have hx : A \ S = Sᶜ ∩ A := by ext v; simp [and_comm]
    have hn := Finset.card_inter_add_card_sdiff A S
    rw [Finset.inter_comm A S,hx,h2,ha] at hn
    exact (no_singleton_intersection G Sᶜ A (hcomp hc).1 hA) (by omega)
  have hc : (S ∩ A).card = 0 ∨ (S ∩ A).card = 3 := by omega
  rcases hc with h0|h3
  · right
    rw [Finset.disjoint_iff_inter_eq_empty,Finset.inter_comm]
    exact Finset.card_eq_zero.mp h0
  · left
    have H : S ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3,ha])
    exact H ▸ Finset.inter_subset_left

end M05.Core
