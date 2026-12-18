import M06V73Intersections
import M05V72Separators
import Mathlib.Data.Finset.Max

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V74
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

def Saturated (r : V → ℝ) (S : Finset V) : Prop :=
  S ≠ Finset.univ ∧ eligible G S ∧ cost G r S = 6

def MaximalSat (r : V → ℝ) (S : Finset V) : Prop :=
  Saturated G r S ∧ ∀ T, Saturated G r T → S ⊆ T → T = S

theorem maximal_exists (r : V → ℝ) (hs : ∃ S, Saturated G r S) :
    ∃ S, MaximalSat G r S := by
  classical
  let F := (Finset.univ : Finset (Finset V)).filter (Saturated G r)
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card (by
    obtain ⟨A,hA⟩ := hs
    exact ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩⟩)
  exact ⟨S,(Finset.mem_filter.mp hS).2,fun T ht hsub =>
    (Finset.eq_of_subset_of_card_le hsub (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))).symm⟩

theorem cutConnected_union {S R : Finset V} (hs : cutConnected G S (inside G S))
    (hr : cutConnected G R (inside G R)) (hi : (S ∩ R).Nonempty) :
    cutConnected G (S ∪ R) (inside G (S ∪ R)) := by
  intro U hU hUne hne
  by_contra! hnoc
  have split (T : Finset V) (hT : T ⊆ S ∪ R) (hTconn : cutConnected G T (inside G T)) :
      U ∩ T = ∅ ∨ U ∩ T = T := by
    by_cases h : (U ∩ T).Nonempty
    · right
      by_contra nh
      obtain ⟨e,he,hce⟩ := hTconn (U ∩ T) Finset.inter_subset_right h nh
      have hh : (U ∩ T) ∩ G.ends e = U ∩ G.ends e := by
        ext u
        have hsub := (mem_inside_iff_endpoints G).mp he
        simp only [Finset.mem_inter]
        tauto
      rw [hh] at hce
      exact hnoc e (internal_mono G hT he) hce
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp h)
  obtain ⟨v,hv⟩ := hi
  obtain ⟨hvS,hvR⟩ := Finset.mem_inter.mp hv
  rcases split S Finset.subset_union_left hs with hS | hS <;>
      rcases split R Finset.subset_union_right hr with hR | hR
  · obtain ⟨w,hw⟩ := hUne
    rcases Finset.mem_union.mp (hU hw) with h | h
    · exact Finset.not_mem_empty _ (hS ▸ Finset.mem_inter.mpr ⟨hw,h⟩)
    · exact Finset.not_mem_empty _ (hR ▸ Finset.mem_inter.mpr ⟨hw,h⟩)
  · have h := Finset.mem_inter.mp (hR.symm ▸ hvR : v ∈ U ∩ R)
    exact Finset.not_mem_empty _ (hS ▸ Finset.mem_inter.mpr ⟨h.1,hvS⟩)
  · have h := Finset.mem_inter.mp (hS.symm ▸ hvS : v ∈ U ∩ S)
    exact Finset.not_mem_empty _ (hR ▸ Finset.mem_inter.mpr ⟨h.1,hvR⟩)
  · apply hne
    refine Finset.Subset.antisymm hU ?_
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (Finset.mem_inter.mp (hS.symm ▸ h : z ∈ U ∩ S)).1
    · exact (Finset.mem_inter.mp (hR.symm ▸ h : z ∈ U ∩ R)).1

theorem eligible_union {S R : Finset V} (hS : eligible G S) (hR : eligible G R)
    (hi : (S ∩ R).Nonempty) : eligible G (S ∪ R) := by
  refine ⟨hS.1.mono Finset.subset_union_left,cutConnected_union G hS.2.1 hR.2.1 hi,?_⟩
  have mono {T U : Finset V} (h : T ⊆ U) (v : V) :
      subdegree G (inside G T) v ≤ subdegree G (inside G U) v :=
    Finset.card_le_card (fun _ hm => Finset.mem_inter.mpr ⟨internal_mono G h (Finset.mem_inter.mp hm).1,(Finset.mem_inter.mp hm).2⟩)
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · exact (hS.2.2 v h).trans (mono Finset.subset_union_left _)
  · exact (hR.2.2 v h).trans (mono Finset.subset_union_right _)

theorem maximal_intersection {r : V → ℝ} (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    {S R : Finset V} (hS : MaximalSat G r S) (hR : Saturated G r R)
    {x : V} (hx : x ∈ S ∩ R) (hdeg : subdegree G (inside G (S ∩ R)) x = 1)
    (outside : ¬ R ⊆ S) :
    6 < cost G r (S ∪ R) ∧ cost G r (S ∩ R) < 6 ∧
    ((S ∩ R).card = 2 ∧ (inside G (S ∩ R)).card = 1 ∨
       (S ∩ R).card = 3 ∧ (inside G (S ∩ R)).card = 2) := by
  have cs := (saturated_complement_core G r hr cap total budget S hS.1.1 hS.1.2.2).1
  have cr := (saturated_complement_core G r hr cap total budget R hR.1 hR.2.2).1
  have cs' : (3 : ℝ) ≤ (cut G S).card := by exact_mod_cast cs
  have cr' : (3 : ℝ) ≤ (cut G R).card := by exact_mod_cast cr
  have hpos : 0 < ∑ v ∈ S ∩ R, r v := Finset.sum_pos (fun v _ => hr v) ⟨x,hx⟩
  have hsum : (∑ v ∈ S ∪ R, r v) + (∑ v ∈ S ∩ R, r v) = (∑ v ∈ S, r v) + (∑ v ∈ R, r v) := Finset.sum_union_inter
  have hlt : (∑ v ∈ S ∪ R, r v) < 1 := by
    have Hs := hS.1.2.2
    have Hr := hR.2.2
    unfold cost at Hs Hr
    linarith
  have hp : S ∪ R ≠ Finset.univ := by
    intro k
    rw [k,total] at hlt
    linarith
  have hE := eligible_union G hS.1.2.1 hR.2.1 ⟨x,hx⟩
  have hge := budget _ hE
  have hstrict : 6 < cost G r (S ∪ R) := by
    apply lt_of_le_of_ne hge
    intro heq
    have hu := hS.2 _ ⟨hp,hE,heq.symm⟩ Finset.subset_union_left
    exact outside (hu ▸ Finset.subset_union_right)
  have hid := M06.V73.cost_inter_union G r S R
  rw [hS.1.2.2,hR.2.2] at hid
  exact ⟨hstrict, by linarith [Nat.cast_nonneg (α := ℝ) (M06.V73.cross G S R).card],
    (M06.V73.pair_intersection G r hr budget S R x hx hdeg hS.1.2.2 hR.2.2 hge).1⟩

end M06.V74
