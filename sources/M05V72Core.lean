import M04TopoPrune
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace M05.Core

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

def eligible (S : Finset V) : Prop :=
  S.Nonempty ∧ cutConnected G S (inside G S) ∧
  ∀ v ∈ S, 2 ≤ subdegree G (inside G S) v

noncomputable def cost (r : V → ℝ) (S : Finset V) : ℝ :=
  6 * (∑ v ∈ S, r v) + (cut G S).card

theorem internal_mono {S U : Finset V} (h : S ⊆ U) : inside G S ⊆ inside G U :=
  fun _ he => (mem_inside_iff_endpoints G).mpr ((mem_inside_iff_endpoints G).mp he |>.trans h)

theorem erase_inside (S : Finset V) (x : V) :
    inside G (S.erase x) = inside G S \ (inside G S ∩ ports G x) := by
  ext e
  simp only [mem_inside_iff_endpoints,Finset.mem_sdiff,Finset.mem_inter,mem_ports]
  constructor
  · intro h
    refine ⟨h.trans (Finset.erase_subset _ _),?_⟩
    rintro ⟨_,hx⟩
    exact (Finset.not_mem_erase x S) (h hx)
  · rintro ⟨h,hh⟩ v hv
    exact Finset.mem_erase.mpr ⟨fun hEq => hh ⟨h,hEq ▸ hv⟩,h hv⟩

theorem erase_degree_edge_count (S : Finset V) (x : V) :
    (inside G (S.erase x)).card + subdegree G (inside G S) x = (inside G S).card := by
  rw [erase_inside,subdegree,Finset.card_sdiff Finset.inter_subset_left]
  have h := Finset.card_le_card (Finset.inter_subset_left :
    inside G S ∩ ports G x ⊆ inside G S)
  omega

theorem erase_cost_decreases (r : V → ℝ) (hpos : ∀ v, 0 < r v)
    (S : Finset V) (x : V) (hx : x ∈ S) (hd : subdegree G (inside G S) x ≤ 1) :
    cost G r (S.erase x) < cost G r S := by
  have ha := local_double_count G S
  have hb := local_double_count G (S.erase x)
  have he := erase_degree_edge_count G S x
  have hc := Finset.card_erase_add_one hx
  have hcut : (cut G (S.erase x)).card + 1 ≤ (cut G S).card := by omega
  have hcast : ((cut G (S.erase x)).card : ℝ) + 1 ≤ (cut G S).card := by exact_mod_cast hcut
  have H := Finset.sum_erase_add (f := r) S hx
  unfold cost
  linarith [hpos x]

theorem cutless_split_inside (S A : Finset V) (hA : A ⊆ S)
    (no_cross : ∀ e ∈ inside G S, (A ∩ G.ends e).card ≠ 1) :
    inside G S = inside G A ∪ inside G (S \ A) := by
  apply Finset.Subset.antisymm
  · intro e he
    have hu := (mem_inside_iff_endpoints G).mp he
    have nh := no_cross _ he
    have hc := Finset.card_le_card (Finset.inter_subset_right : A ∩ G.ends e ⊆ G.ends e)
    rw [G.loopless e] at hc
    have hc' : (A ∩ G.ends e).card = 0 ∨ (A ∩ G.ends e).card = 2 := by omega
    rcases hc' with h0|h2
    · apply Finset.mem_union.mpr
      right
      apply (mem_inside_iff_endpoints G).mpr
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨hu hv,?_⟩
      intro hvA
      have hh := Finset.mem_inter.mpr ⟨hvA,hv⟩
      rw [Finset.card_eq_zero.mp h0] at hh
      exact Finset.not_mem_empty _ hh
    · apply Finset.mem_union.mpr
      left
      apply (mem_inside_iff_endpoints G).mpr
      have hh : A ∩ G.ends e = G.ends e := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_right (by rw [h2,G.loopless])
      exact hh ▸ Finset.inter_subset_left
  · exact Finset.union_subset (internal_mono G hA) (internal_mono G Finset.sdiff_subset)

theorem cutless_split_counts (S A : Finset V) (hA : A ⊆ S)
    (no_cross : ∀ e ∈ inside G S, (A ∩ G.ends e).card ≠ 1) :
    A.card + (S \ A).card = S.card ∧
    (inside G A).card + (inside G (S \ A)).card = (inside G S).card ∧
    (cut G A).card + (cut G (S \ A)).card = (cut G S).card := by
  have hc : A.card + (S \ A).card = S.card := by
    have h := Finset.card_le_card hA
    rw [Finset.card_sdiff hA]
    omega
  have he : (inside G A).card + (inside G (S \ A)).card = (inside G S).card := by
    rw [cutless_split_inside G S A hA no_cross,Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro e ha hb
    have hh := Finset.card_pos.mp (by rw [G.loopless e]; decide)
    obtain ⟨v,hv⟩ := hh
    have hy := (mem_inside_iff_endpoints G).mp ha hv
    exact (Finset.mem_sdiff.mp ((mem_inside_iff_endpoints G).mp hb hv)).2 hy
  refine ⟨hc,he,?_⟩
  have h1 := local_double_count G S
  have h2 := local_double_count G A
  have h3 := local_double_count G (S \ A)
  omega

theorem cutless_split_cost (r : V → ℝ) (S A : Finset V)
    (hA : A ⊆ S) (nc : ∀ e ∈ inside G S, (A ∩ G.ends e).card ≠ 1) :
    cost G r A + cost G r (S \ A) = cost G r S := by
  have h := (cutless_split_counts G S A hA nc).2.2
  have ha : ((cut G A).card : ℝ) + (cut G (S \ A)).card = (cut G S).card := by exact_mod_cast h
  have hs := Finset.sum_sdiff (f := r) hA
  unfold cost
  linarith

/-- Find a connected core by deleting low-degree vertices or taking a dense
side of a cut without internal crossing. Strictness of the budget price holds
at every proper reduction, so equality identifies the entire initial set. -/
theorem connected_core_or_whole (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (S : Finset V) (hn : S.Nonempty) (hd : S.card ≤ (inside G S).card) :
    ∃ U ⊆ S, eligible G U ∧ U.card ≤ (inside G U).card ∧
      (U = S ∨ cost G r U < cost G r S) := by
  classical
  suffices hh : ∀ n (S : Finset V), S.card = n → S.Nonempty →
    S.card ≤ (inside G S).card →
    ∃ U ⊆ S, eligible G U ∧ U.card ≤ (inside G U).card ∧
      (U = S ∨ cost G r U < cost G r S) by exact hh S.card S rfl hn hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hne hden
    by_cases hmin : ∀ v ∈ S, 2 ≤ subdegree G (inside G S) v
    · by_cases hconn : cutConnected G S (inside G S)
      · exact ⟨S,Finset.Subset.refl S,⟨hne,hconn,hmin⟩,hden,Or.inl rfl⟩
      · unfold cutConnected at hconn
        push_neg at hconn
        obtain ⟨A,ha,han,hneA,hcut⟩ := hconn
        let B := S \ A
        have hBn : B.Nonempty := Finset.sdiff_nonempty.mpr (fun hh => hneA (Finset.Subset.antisymm ha hh))
        have hc := cutless_split_counts G S A ha hcut
        have hca : A.card + B.card = S.card := hc.1
        have hce : (inside G A).card + (inside G B).card = (inside G S).card := hc.2.1
        have haS : A.card < n := by
          have := Finset.card_pos.mpr hBn
          omega
        have hbS : B.card < n := by
          have := Finset.card_pos.mpr han
          omega
        have forb (W : Finset V) (hw : W.Nonempty) : 0 < cost G r W := by
          have hp : 0 < ∑ x ∈ W, r x := Finset.sum_pos (fun x _ => hr x) hw
          unfold cost
          linarith [Nat.cast_nonneg (α := ℝ) (cut G W).card]
        have hcost := cutless_split_cost G r S A ha hcut
        by_cases had : A.card ≤ (inside G A).card
        · obtain ⟨U,hu,hp,hd,hok⟩ := ih _ haS A rfl han had
          refine ⟨U,hu.trans ha,hp,hd,Or.inr ?_⟩
          rcases hok with rfl|hs <;> linarith [forb B hBn]
        · have hbD : B.card ≤ (inside G B).card := by omega
          obtain ⟨U,hu,hp,hd,hok⟩ := ih _ hbS B rfl hBn hbD
          refine ⟨U,hu.trans Finset.sdiff_subset,hp,hd,Or.inr ?_⟩
          rcases hok with rfl|hs <;> linarith [forb A han]
    · push_neg at hmin
      obtain ⟨v,hv,hdeg⟩ := hmin
      have hv1 : subdegree G (inside G S) v ≤ 1 := by omega
      have hE := erase_degree_edge_count G S v
      have hV := Finset.card_erase_add_one hv
      have hS2 : 2 ≤ S.card := by
        by_contra h
        have hn := Finset.card_pos.mpr hne
        have hs : S.card = 1 := by omega
        have hN := local_double_count G S
        have hNo : inside G S = ∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro e he
          have := Finset.card_le_card ((mem_inside_iff_endpoints G).mp he)
          rw [G.loopless,hs] at this
          omega
        simp [hNo,hs] at hden
      have heN : (S.erase v).Nonempty := Finset.card_pos.mp (by omega)
      have hd' : (S.erase v).card ≤ (inside G (S.erase v)).card := by omega
      obtain ⟨U,hu,huE,hud,huc⟩ := ih _ (by omega) (S.erase v) rfl heN hd'
      refine ⟨U,hu.trans (Finset.erase_subset v S),huE,hud,Or.inr ?_⟩
      have hc := erase_cost_decreases G r hr S v hv hv1
      rcases huc with rfl|hh
      · exact hc
      · exact hh.trans hc

end M05.Core
