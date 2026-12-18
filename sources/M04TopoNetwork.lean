import M04TopoRates
import V57Boundary

open scoped BigOperators
open TIR2.V57.Geometry
namespace TIR2.Amigo04.Topology

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

def subdegree (F : Finset E) (v : V) : Nat := (F ∩ ports G v).card

theorem subdegree_le_three (F : Finset E) (v : V) : subdegree G F v ≤ 3 := by
  have h := Finset.card_le_card (Finset.inter_subset_right : F ∩ ports G v ⊆ ports G v)
  have hc : (ports G v).card=3 := G.cubic v
  rwa [hc] at h

omit [DecidableEq E] in
theorem mem_inside_iff_endpoints {S : Finset V} {e : E} : e ∈ inside G S ↔ G.ends e ⊆ S := by
  simp only [inside,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    have hi : S ∩ G.ends e = G.ends e := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by rw [h,G.loopless])
    exact hi ▸ Finset.inter_subset_left
  · intro h
    rw [Finset.inter_eq_right.mpr h,G.loopless]

theorem subgraph_handshake (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S) :
    (∑ v ∈ S, subdegree G F v)=2*F.card := by
  simp only [subdegree]
  calc
    (∑ v ∈ S, (F ∩ ports G v).card) =
        ∑ v ∈ S, ∑ e ∈ F, if v ∈ G.ends e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      have hf : F.filter (fun e => v ∈ G.ends e) = F ∩ ports G v := by
        ext e
        simp [ports]
      rw [← Finset.sum_filter,hf]
      simp
    _ = ∑ e ∈ F, ∑ v ∈ S, if v ∈ G.ends e then 1 else 0 := Finset.sum_comm
    _ = 2*F.card := by
      have hh (e : E) (he : e ∈ F) : (∑ v ∈ S, if v ∈ G.ends e then 1 else 0)=2 := by
        rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr ((mem_inside_iff_endpoints G).mp (hF he))]
        simp [G.loopless]
      rw [Finset.sum_congr rfl hh]
      simp [Nat.mul_comm]

/-- Cubicity records omitted internal edges twice, whereas each genuine exterior
edge is counted once. This is the cut test used by the separator proof. -/
theorem subgraph_deficiency_cut (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S) :
    3*S.card=(cut G S).card + 2*((inside G S).card-F.card) + ∑ v ∈ S, subdegree G F v := by
  rw [subgraph_handshake G S F hF]
  have hi := local_double_count G S
  have hc := Finset.card_le_card hF
  omega

def degClass (S : Finset V) (F : Finset E) (q : Nat) :=
  S.filter (fun v => subdegree G F v=q)

theorem degClass_ones_twos_threes (S : Finset V) (F : Finset E)
    (hpos : ∀ v ∈ S, 0<subdegree G F v) :
    S.card = (degClass G S F 1).card+(degClass G S F 2).card+(degClass G S F 3).card ∧
    (∑ v ∈ S, subdegree G F v) =
      (degClass G S F 1).card+2*(degClass G S F 2).card+3*(degClass G S F 3).card := by
  have ht (v : V) (hv : v ∈ S) :
      subdegree G F v = 1 ∨ subdegree G F v = 2 ∨ subdegree G F v = 3 := by
    have hp := hpos v hv
    have hh := subdegree_le_three G F v
    omega
  have he (v : V) (hv : v ∈ S) :
      (1:ℕ) = (if subdegree G F v=1 then 1 else 0) +
              (if subdegree G F v=2 then 1 else 0) +
              (if subdegree G F v=3 then 1 else 0) := by
    rcases ht v hv with h|h|h <;> simp [h]
  have hd (v : V) (hv : v ∈ S) :
      subdegree G F v = (if subdegree G F v=1 then 1 else 0) +
                        (if subdegree G F v=2 then 2 else 0) +
                        (if subdegree G F v=3 then 3 else 0) := by
    rcases ht v hv with h|h|h <;> simp [h]
  constructor
  · calc
      S.card = ∑ v ∈ S, (1:ℕ) := by simp
      _ = _ := by
        rw [Finset.sum_congr rfl he]
        simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
          smul_eq_mul,mul_one,degClass]
  · rw [Finset.sum_congr rfl hd]
    simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
      smul_eq_mul,mul_one,degClass]
    omega

/-- Finite graph version of the price domination for one pruned component. -/
theorem v63_network_component (S : Finset V) (F : Finset E) (hF : F ⊆ inside G S)
    (hpos : ∀ v ∈ S, 2≤subdegree G F v) (r : V → ℚ)
    (hr : 1 ≤ (∑ v ∈ S, r v)+((cut G S).card:ℚ)/6) :
    (F.card:ℚ)-(S.card:ℚ)+1 ≤ ∑ v ∈ S, degreePrice (r v) (subdegree G F v) := by
  obtain ⟨hn,hs⟩ := degClass_ones_twos_threes G S F (fun v hv => by have := hpos v hv; omega)
  have h₀ : (degClass G S F 1).card=0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro v hv
    exfalso
    simp only [degClass,Finset.mem_filter] at hv
    have := hpos v hv.1
    omega
  simp only [h₀,zero_add,mul_zero] at hn hs
  have hD := subgraph_deficiency_cut G S F hF
  have hH := subgraph_handshake G S F hF
  set B := (degClass G S F 2).card
  set A := (degClass G S F 3).card
  have hC : (cut G S).card ≤ B := by omega
  have hP (v : V) (hv : v ∈ S) :
      degreePrice (r v) (subdegree G F v) = r v +
        (if subdegree G F v=2 then (1:ℚ)/6 else 0) +
        (if subdegree G F v=3 then (1:ℚ)/2 else 0) := by
    have hp := hpos v hv
    have hh := subdegree_le_three G F v
    have hd : subdegree G F v=2 ∨ subdegree G F v=3 := by omega
    rcases hd with h|h <;> simp [degreePrice,h] <;> ring
  rw [Finset.sum_congr rfl hP]
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (F.card:ℚ)-(S.card:ℚ)+1 ≤ (∑ v ∈ S, r v)+(B:ℚ)*(1/6)+(A:ℚ)*(1/2)
  rw [hn]
  push_cast
  have hX := v63_component_price (∑ v ∈ S, r v) B A F.card (cut G S).card
    (by omega) hC hr
  linarith

end TIR2.Amigo04.Topology
