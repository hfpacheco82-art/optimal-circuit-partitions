import M05V72Core
import Mathlib.Tactic

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core

namespace M06.V73
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

def cross (S T : Finset V) : Finset E :=
  inside G (S ∪ T) \ (inside G S ∪ inside G T)

theorem inside_inter (S T : Finset V) : inside G (S ∩ T) = inside G S ∩ inside G T := by
  ext e
  simp only [Finset.mem_inter, mem_inside_iff_endpoints, Finset.subset_iff]
  exact ⟨fun h => ⟨fun _ hx => (h hx).1,fun _ hx => (h hx).2⟩,fun h _ hx => ⟨h.1 hx,h.2 hx⟩⟩

theorem cost_count (r : V → ℝ) (S : Finset V) :
    cost G r S = 6 * (∑ v ∈ S, r v) + 3 * (S.card : ℝ) - 2 * ((inside G S).card : ℝ) := by
  have h := local_double_count G S
  have h' : (cut G S).card + 2 * (inside G S).card = 3 * S.card := by omega
  have h'' : ((cut G S).card : ℝ) + 2 * ((inside G S).card : ℝ) = 3 * (S.card : ℝ) := by
    exact_mod_cast h'
  unfold cost
  linarith

theorem cost_inter_union (r : V → ℝ) (S T : Finset V) :
    cost G r S + cost G r T =
      cost G r (S ∪ T) + cost G r (S ∩ T) + 2 * ((cross G S T).card : ℝ) := by
  have hV : ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) + T.card := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  have hE := Finset.card_union_add_card_inter (inside G S) (inside G T)
  rw [← inside_inter G] at hE
  have hsub : inside G S ∪ inside G T ⊆ inside G (S ∪ T) :=
    Finset.union_subset (internal_mono G Finset.subset_union_left) (internal_mono G Finset.subset_union_right)
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  change (cross G S T).card + (inside G S ∪ inside G T).card = (inside G (S ∪ T)).card at hc
  have he' : (inside G (S ∪ T)).card + (inside G (S ∩ T)).card =
    (inside G S).card + (inside G T).card + (cross G S T).card := by omega
  have he : ((inside G (S ∪ T)).card : ℝ) + ((inside G (S ∩ T)).card : ℝ) =
    ((inside G S).card : ℝ) + ((inside G T).card : ℝ) + ((cross G S T).card : ℝ) := by exact_mod_cast he'
  have hR : (∑ v ∈ S ∪ T, r v) + (∑ v ∈ S ∩ T, r v) = (∑ v ∈ S, r v) + (∑ v ∈ T, r v) := Finset.sum_union_inter
  simp only [cost_count]
  linarith

theorem cost_excludes_dense_at_leaf (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (S : Finset V) (x : V) (hx : x ∈ S)
    (hdeg : subdegree G (inside G S) x ≤ 1) (hcost : cost G r S ≤ 6) :
    (inside G S).card < S.card := by
  by_contra! h
  obtain ⟨U, _, hU, _, heq⟩ :=
    connected_core_or_whole G r hr S ⟨x,hx⟩ h
  rcases heq with rfl|hs
  · have := hU.2.2 x hx
    omega
  · linarith [budget U hU]

/-- At a common leaf the intersection has the exact sizes of an edge or
three-vertex path; the pair admits no uncovered edge in its union. -/
theorem pair_intersection (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (S T : Finset V) (x : V) (hx : x ∈ S ∩ T)
    (hdeg : subdegree G (inside G (S ∩ T)) x = 1)
    (hs : cost G r S = 6) (ht : cost G r T = 6)
    (hu : 6 ≤ cost G r (S ∪ T)) :
    (((S ∩ T).card = 2 ∧ (inside G (S ∩ T)).card = 1) ∨
     ((S ∩ T).card = 3 ∧ (inside G (S ∩ T)).card = 2)) ∧ cross G S T = ∅ := by
  let I := S ∩ T
  change subdegree G (inside G I) x = 1 at hdeg
  change ((_root_.Finset.card I = 2 ∧ (inside G I).card = 1) ∨ (I.card = 3 ∧ (inside G I).card = 2)) ∧ cross G S T = ∅
  have hid := cost_inter_union G r S T
  have hcard : (1 : ℕ) ≤ (inside G I).card := by
    have hh := Finset.card_le_card (Finset.inter_subset_left :
      inside G I ∩ ports G x ⊆ inside G I)
    unfold subdegree at hdeg
    omega
  have hcost : cost G r I ≤ 6 := by
    have hh := Nat.cast_nonneg (α := ℝ) (cross G S T).card
    change cost G r S + cost G r T = cost G r (S ∪ T) + cost G r I + 2 * _ at hid
    linarith
  have hd := cost_excludes_dense_at_leaf G r hr budget I x hx (by omega) hcost
  have hR : 0 < ∑ v ∈ I, r v := Finset.sum_pos (fun v _ => hr v) ⟨x,hx⟩
  have hE : ((inside G I).card : ℝ) + 1 ≤ (I.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hd
  have hv : 2 ≤ I.card := by omega
  have hv' : (2 : ℝ) ≤ I.card := by exact_mod_cast hv
  have hc := cost_count G r I
  have h3r : (I.card : ℝ) < 4 := by linarith
  have h3 : I.card < 4 := by exact_mod_cast h3r
  have hlow : 4 < cost G r I := by linarith
  refine ⟨?_,?_⟩
  · by_cases h : I.card = 2
    · exact Or.inl ⟨h,by omega⟩
    · have h' : I.card = 3 := by omega
      refine Or.inr ⟨h',?_⟩
      by_contra H
      have hh : (inside G I).card = 1 := by omega
      rw [h',hh] at hc
      norm_num at hc
      linarith
  · apply Finset.card_eq_zero.mp
    by_contra H
    have hh : 1 ≤ (cross G S T).card := Nat.pos_of_ne_zero H
    have hh' : (1 : ℝ) ≤ (cross G S T).card := by exact_mod_cast hh
    change cost G r S + cost G r T = cost G r (S ∪ T) + cost G r I + 2 * _ at hid
    linarith

#print axioms M06.V73.cost_inter_union
#print axioms M06.V73.pair_intersection
end M06.V73
