import M06V74Crossing

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
open M06.V73 (cross inside_inter)
namespace M06.V74
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

theorem port_count_inter (S R : Finset V) (v : V) :
    subdegree G (inside G S) v + subdegree G (inside G R) v ≤
      3 + subdegree G (inside G (S ∩ R)) v := by
  let A := inside G S ∩ ports G v
  let B := inside G R ∩ ports G v
  have hc : A ∩ B = inside G (S ∩ R) ∩ ports G v := by
    ext e
    simp only [A,B,inside_inter,Finset.mem_inter]
    tauto
  have card := Finset.card_union_add_card_inter A B
  have hsub : A ∪ B ⊆ ports G v := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hub := Finset.card_le_card hsub
  change (A ∪ B).card ≤ (ports G v).card at hub
  have cc : (ports G v).card = 3 := G.cubic v
  rw [cc] at hub
  change A.card + B.card ≤ 3 + (inside G (S ∩ R) ∩ ports G v).card
  rw [← hc]
  omega

theorem maximal_crossing_classification {r : V → ℝ} (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    {S R : Finset V} (hS : MaximalSat G r S) (hR : Saturated G r R)
    {x : V} (hx : x ∈ S ∩ R) (hdeg : subdegree G (inside G (S ∩ R)) x = 1) :
    let I := S ∩ R
    let t := (cross G I (R \ I)).card
    2 ≤ t ∧ t ≤ I.card ∧ I.card ≤ 3 ∧ (Cycle G R ↔ t = 2) := by
  dsimp only
  have hp : ¬ R ⊆ S := by
    intro ht
    have H := hR.2.1.2.2 x (Finset.mem_inter.mp hx).2
    rw [Finset.inter_eq_right.mpr ht] at hdeg
    omega
  have path := (maximal_intersection G hr cap total budget hS hR hx hdeg hp).2.2
  have hlo : 2 ≤ (S ∩ R).card := by rcases path with h | h <;> omega
  have hhi : (S ∩ R).card ≤ 3 := by rcases path with h | h <;> omega
  have he : (inside G (S ∩ R)).card + 1 = (S ∩ R).card := by
    rcases path with h | h <;> omega
  have hp' : (R \ (S ∩ R)).Nonempty := Finset.sdiff_nonempty.mpr (fun H => hp (H.trans Finset.inter_subset_left))
  have port (v : V) (hv : v ∈ S ∩ R) :
      subdegree G (inside G R) v ≤ subdegree G (inside G (S ∩ R)) v + 1 := by
    have hh := port_count_inter G S R v
    have hs := hS.1.2.1.2.2 v (Finset.mem_inter.mp hv).1
    omega
  obtain ⟨hl,hu,iff⟩ := crossing_classification G hr budget hR Finset.inter_subset_right he ⟨x,hx⟩ hlo hp' port
  exact ⟨hl,hu,hhi,iff⟩

theorem maximal_crossing_through_interior_is_cycle {r : V → ℝ} (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    {S R : Finset V} (hS : MaximalSat G r S) (hR : Saturated G r R)
    {x u : V} (hx : x ∈ S ∩ R) (hdeg : subdegree G (inside G (S ∩ R)) x = 1)
    (hu : u ∈ S ∩ R) (interior : subdegree G (inside G S) u = 3) :
    Cycle G R := by
  let I := S ∩ R
  change x ∈ I at hx
  have ⟨hlo,_,hhi,cyc⟩ := maximal_crossing_classification G hr cap total budget hS hR hx hdeg
  have hh (v : V) (hv : v ∈ I.erase u) :
      subdegree G (inside G R) v ≤ subdegree G (inside G I) v + 1 := by
    have H := port_count_inter G S R v
    have hs := hS.1.2.1.2.2 v (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).1
    change subdegree G (inside G R) v ≤ subdegree G (inside G (S ∩ R)) v + 1
    omega
  have Hu := port_count_inter G S R u
  have hu' : subdegree G (inside G R) u ≤ subdegree G (inside G I) u := by
    change subdegree G (inside G R) u ≤ subdegree G (inside G (S ∩ R)) u
    omega
  have sum := Finset.sum_le_sum (s := I.erase u) hh
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have ha := Finset.sum_erase_add (f := fun v => subdegree G (inside G R) v) I hu
  have hb := Finset.sum_erase_add (f := fun v => subdegree G (inside G I) v) I hu
  have hc := Finset.card_erase_add_one hu
  change (I.erase u).card + 1 = I.card at hc
  have he := cross_degree_sum G R I Finset.inter_subset_right
  have hf := subgraph_handshake G I (inside G I) (Finset.Subset.refl _)
  change 2 ≤ (cross G I (R \ I)).card at hlo
  change I.card ≤ 3 at hhi
  apply cyc.mpr
  change (cross G I (R \ I)).card = 2
  change (∑ v ∈ I.erase u, subdegree G (inside G R) v) ≤
    (∑ v ∈ I.erase u, subdegree G (inside G I) v) + (I.erase u).card * 1 at sum
  change (∑ v ∈ I.erase u, subdegree G (inside G R) v) + subdegree G (inside G R) u =
    (∑ v ∈ I, subdegree G (inside G R) v) at ha
  change (∑ v ∈ I.erase u, subdegree G (inside G I) v) + subdegree G (inside G I) u =
    (∑ v ∈ I, subdegree G (inside G I) v) at hb
  omega

theorem cycle_short_of_saturated {r : V → ℝ} (hr : ∀ v, 0 < r v)
    {S : Finset V} (hs : Saturated G r S) (cyc : Cycle G S)
    (noTriangle : ¬ ∃ U : Finset V, U.card = 3 ∧ (inside G U).card = 3) :
    S.card = 4 ∨ S.card = 5 := by
  have ee := (cycle_iff_edgecount G hs.2.1).mp cyc
  have h3 := eligible_card_ge G S hs.2.1
  have ht : S.card ≠ 3 := fun h => noTriangle ⟨S,h,ee.trans h⟩
  have hc := M06.V73.cost_count G r S
  have eR : ((inside G S).card : ℝ) = S.card := by exact_mod_cast ee
  have hp : 0 < ∑ v ∈ S, r v := Finset.sum_pos (fun v _ => hr v) hs.2.1.1
  have hf : (S.card : ℝ) < 6 := by linarith [hs.2.2]
  have hS : S.card < 6 := by exact_mod_cast hf
  omega

end M06.V74
