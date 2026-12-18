import M06V77Maximal

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V77

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

noncomputable def cover (F : Finset (Finset V)) (m : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S ∈ F, if v∈S then m S else 0
noncomputable def outgoing (F : Finset (Finset V)) (m : Finset V → ℝ) (v : V) (e : E) : ℝ :=
  ∑ S ∈ F, if v∈S ∧ e∉inside G S then m S else 0
noncomputable def lowMass (F : Finset (Finset V)) (m : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S ∈ F, if v∈S ∧ deg G S v=2 then m S else 0
noncomputable def highMass (F : Finset (Finset V)) (m : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S ∈ F, if v∈S ∧ deg G S v=3 then m S else 0

theorem exit_is_a_cut {S : Finset V} {v : V} {e : E}
    (hv : v∈S) (he : e∈ports G v) :
    e∉inside G S ↔ e∈cut G S := by
  have hn : (S ∩ G.ends e).Nonempty :=
    ⟨v,Finset.mem_inter.mpr ⟨hv,(mem_ports G v e).mp he⟩⟩
  have hpos := Finset.card_pos.mpr hn
  have hmax := Finset.card_le_card (Finset.inter_subset_right : S ∩ G.ends e ⊆ G.ends e)
  rw [G.loopless] at hmax
  simp only [inside,cut,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem exits_count (S : Finset V) (v : V) :
    ((ports G v).filter (fun e => e∉inside G S)).card + deg G S v = 3 := by
  have he : (ports G v).filter (fun e => e∉inside G S) =
      ports G v \ (inside G S ∩ ports G v) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [he]
  exact (Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right).trans (G.cubic v)

theorem outgoing_partition (r : V → ℝ) (F : Finset (Finset V))
    (hF : ∀ S∈F, saturated G r S)
    (m : Finset V → ℝ) (v : V) :
    (∑ e ∈ ports G v, outgoing G F m v e) = lowMass G F m v := by
  unfold outgoing lowMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hs
  by_cases hv : v∈S
  · have hlo : 2 ≤ deg G S v := (hF S hs).1.2.2 v hv
    have hhi := deg_le_three G S v
    have ho := exits_count G S v
    simp only [hv,true_and]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    by_cases h : deg G S v=2
    · have hp : ((ports G v).filter (fun e => e∉inside G S)).card=1 := by omega
      simp [hp,h]
    · have hp : ((ports G v).filter (fun e => e∉inside G S)).card=0 := by omega
      simp [hp,h]
  · simp [hv]

theorem local_mass_partition (r : V → ℝ) (F : Finset (Finset V))
    (hF : ∀ S∈F, saturated G r S)
    (m : Finset V → ℝ) (v : V) :
    cover F m v = lowMass G F m v + highMass G F m v := by
  unfold cover lowMass highMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hs
  by_cases hv : v ∈ S
  · have h2 : 2 ≤ deg G S v := (hF S hs).1.2.2 v hv
    have h3 := deg_le_three G S v
    have hh : deg G S v=2 ∨ deg G S v=3 := by omega
    rcases hh with h|h <;> simp [hv,h]
  · simp [hv]

/-- The anchor-to-branch-elimination step only needs the total outgoing
mass per vertex, not the distribution over the three ports. Later steps
use the individual equations; this lemma does not claim their redundancy. -/
theorem no_positive_branch (r : V → ℝ)
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6) (total : ∑ v,r v = 1)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (F : Finset (Finset V)) (hF : ∀ S∈F, saturated G r S)
    (m : Finset V → ℝ) (hm : ∀ S∈F, 0 ≤ m S) (k : ℝ)
    (hk : ∀ v, cover F m v = k)
    (hex : ∀ v, (∑ e∈ports G v, outgoing G F m v e) = 3) :
    k = 3 ∧ ∀ S ∈ F, 0 < m S → ∀ v∈S, deg G S v = 2 := by
  classical
  have zero_from (v : V) (h : ∀ S∈F, v∈S → deg G S v=2) : highMass G F m v = 0 := by
    unfold highMass
    apply Finset.sum_eq_zero
    intro S hS
    by_cases hv : v∈S
    · simp [hv,h S hS hv]
    · simp [hv]
  have low (v : V) : lowMass G F m v = 3 :=
    (outgoing_partition G r F hF m v).symm.trans (hex v)
  have hk3 : k=3 := by
    by_cases ex : ∃ S, saturated G r S ∧ branches G S
    · obtain ⟨v,hv⟩ := maximal_anchor G r hr cap total budget ex
      linarith [hk v, local_mass_partition G r F hF m v, low v,
        zero_from v (fun S hS => hv S (hF S hS))]
    · have hne : (Finset.univ : Finset V).Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at total
        norm_num at total
      obtain ⟨v,_⟩ := hne
      have hh (S : Finset V) (hS : S∈F) (hv : v∈S) : deg G S v=2 := by
        have hmin : 2 ≤ deg G S v := (hF S hS).1.2.2 v hv
        have hmax := deg_le_three G S v
        have hn : deg G S v ≠ 3 := fun he => ex ⟨S,hF S hS,v,hv,he⟩
        omega
      linarith [hk v, local_mass_partition G r F hF m v,low v,zero_from v hh]
  refine ⟨hk3,?_⟩
  intro S hS hpos v hv
  have he : highMass G F m v = 0 := by
    linarith [hk v,local_mass_partition G r F hF m v,low v]
  have hmin : 2 ≤ deg G S v := (hF S hS).1.2.2 v hv
  have hmax := deg_le_three G S v
  by_contra hn
  have hv3 : deg G S v=3 := by omega
  have hterm : m S ≤ highMass G F m v := by
    unfold highMass
    have hh := Finset.single_le_sum (f:=fun T => if v∈T ∧ deg G T v=3 then m T else 0)
      (fun T hT => by by_cases h : v∈T ∧ deg G T v=3 <;> simp [h,hm T hT]) hS
    simpa [hv,hv3] using hh
  linarith

theorem unit_ports_give_total (F : Finset (Finset V)) (m : Finset V → ℝ)
    (unit : ∀ v e, e∈ports G v → outgoing G F m v e=1) :
    ∀ v, (∑ e∈ports G v, outgoing G F m v e)=3 := by
  intro v
  rw [Finset.sum_congr rfl (unit v),Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast G.cubic v

end M06.V77
