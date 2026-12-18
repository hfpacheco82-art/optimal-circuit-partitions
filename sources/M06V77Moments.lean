import M06V77Balance
import Mathlib.Tactic.Ring

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V77

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem no_triangle_from_unit_exits (r : V → ℝ)
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6) (total : ∑ v,r v = 1)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (F : Finset (Finset V)) (hF : ∀ S∈F, saturated G r S)
    (m : Finset V → ℝ)
    (unit : ∀ v e, e∈ports G v → outgoing G F m v e=1) :
    ¬ ∃ A : Finset V, A.card=3 ∧ (inside G A).card=3 := by
  rintro ⟨A,hA,hAE⟩
  have he := M05.V72.triangle_eligible_automatic G A hA hAE
  obtain ⟨e,heI⟩ := Finset.card_pos.mp (by omega : 0 < (inside G A).card)
  have heends : (G.ends e).Nonempty := Finset.card_pos.mp (by rw [G.loopless]; decide)
  obtain ⟨v,hv⟩ := heends
  have heSub := (mem_inside_iff_endpoints G).mp heI
  have hport := (mem_ports G v e).mpr hv
  have hz : outgoing G F m v e = 0 := by
    unfold outgoing
    apply Finset.sum_eq_zero
    intro S hS
    have H := hF S hS
    have hsplit := triangle_indivisible G r hr cap total budget S A H.2.1 H.1 H.2.2 he hA hAE
    apply if_neg
    rintro ⟨hvS,heS⟩
    rcases hsplit with hh|hh
    · exact heS ((mem_inside_iff_endpoints G).mpr (heSub.trans hh))
    · exact Finset.disjoint_left.mp hh (heSub hv) hvS
  linarith [unit v e hport]

theorem cut_eq_card_of_degree_two (S : Finset V) (hs : eligible G S)
    (hd : ∀ v∈S, deg G S v=2) : (cut G S).card = S.card := by
  rw [boundary_as_degree_two G S hs]
  congr 1
  unfold degClass
  apply Finset.filter_true_of_mem
  exact hd

theorem positive_cycles_short (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (S : Finset V) (hs : saturated G r S) (hd : ∀ v∈S, deg G S v=2)
    (ntri : ¬ ∃ A : Finset V, A.card=3 ∧ (inside G A).card=3) :
    S.card = 4 ∨ S.card = 5 := by
  have hcut := cut_eq_card_of_degree_two G S hs.1 hd
  have hmin := M05.Core.eligible_card_ge G S hs.1
  have hcost := hs.2.2
  unfold cost at hcost
  rw [hcut] at hcost
  have hp : 0 < ∑ v∈S,r v := Finset.sum_pos (fun v _ => hr v) hs.1.1
  have hm : S.card < 6 := by
    have h : (S.card : ℝ) < 6 := by linarith
    exact_mod_cast h
  have hne : S.card ≠ 3 := by
    intro h
    have hh := local_double_count G S
    apply ntri
    exact ⟨S,h,by omega⟩
  omega

theorem cover_moment (F : Finset (Finset V)) (m : Finset V → ℝ) (r : V → ℝ) :
    (∑ S ∈ F, m S * ∑ v ∈ S,r v) = ∑ v, r v * cover F m v := by
  unfold cover
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hs
  simp_rw [mul_ite,mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext v; simp
  · intro v hv
    have hv' : v∈S := by simpa using hv
    simp [hv',mul_comm]

theorem cut_moment (r : V → ℝ) (F : Finset (Finset V)) (hF : ∀ S∈F, saturated G r S) (m : Finset V → ℝ) :
    (∑ S ∈ F, m S * (cut G S).card) = ∑ v, lowMass G F m v := by
  unfold lowMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hs
  rw [boundary_as_degree_two G S (hF S hs).1,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have h : Finset.univ.filter (fun v => v∈S ∧ deg G S v=2) =
      degClass G S (inside G S) 2 := by ext v; simp [degClass,deg]
  rw [h,mul_comm]

theorem saturation_moment (r : V → ℝ) (F : Finset (Finset V)) (hF : ∀ S∈F, saturated G r S)
    (m : Finset V → ℝ) (k : ℝ) (hk : ∀ v, cover F m v=k)
    (hl : ∀ v, lowMass G F m v=3) (total : ∑ v,r v=1) :
    6 * (∑ S∈F,m S) = 6*k+3*(Fintype.card V : ℝ) := by
  have hSat : ∑ S ∈ F, m S * cost G r S = 6 * ∑ S ∈ F,m S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hs
    rw [(hF S hs).2.2,mul_comm]
  have hSplit : ∑ S ∈ F, m S * cost G r S =
      6 * (∑ S ∈ F,m S * ∑ v ∈ S,r v) + ∑ S ∈ F,m S * (cut G S).card := by
    unfold cost
    simp_rw [mul_add,mul_left_comm (m _) 6,Finset.sum_add_distrib,Finset.mul_sum]
  rw [hSplit,cover_moment F m r,cut_moment G r F hF m] at hSat
  simp only [hk,hl,← Finset.sum_mul,total,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hSat
  linarith

theorem pentagons_force_thirty (r : V → ℝ) (F : Finset (Finset V))
    (hF : ∀ S∈F, saturated G r S) (m : Finset V → ℝ)
    (hk : ∀ v, cover F m v=3) (hl : ∀ v, lowMass G F m v=3)
    (total : ∑ v,r v=1)
    (h5 : ∀ S∈F, m S ≠ 0 → S.card=5) :
    Fintype.card V=30 := by
  have hs := saturation_moment G r F hF m 3 hk hl total
  have hm := cover_moment F m (fun _ => 1)
  simp only [one_mul,hk,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at hm
  have hp : ∑ S∈F,m S * (S.card : ℝ) = 5 * ∑ S∈F,m S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases h : m S=0
    · simp [h]
    · rw [h5 S hS h]
      push_cast
      ring
  rw [hp] at hm
  have he : (Fintype.card V : ℝ)=30 := by linarith
  exact_mod_cast he

end M06.V77
