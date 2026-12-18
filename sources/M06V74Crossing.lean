import M06V74Maximal
import M06V74Face

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
namespace M06.V74
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

open M06.V73 (cross cost_inter_union)
def Cycle (S : Finset V) : Prop := ∀ v ∈ S, subdegree G (inside G S) v = 2

theorem degree_mono_inside {S T : Finset V} (h : S ⊆ T) (v : V) :
    subdegree G (inside G S) v ≤ subdegree G (inside G T) v :=
  Finset.card_le_card (fun _ hm => Finset.mem_inter.mpr ⟨internal_mono G h (Finset.mem_inter.mp hm).1,
    (Finset.mem_inter.mp hm).2⟩)

theorem cycle_iff_edgecount {R : Finset V} (hR : eligible G R) :
    Cycle G R ↔ (inside G R).card = R.card := by
  have hh := subgraph_handshake G R (inside G R) (Finset.Subset.refl _)
  constructor
  · intro h
    rw [Finset.sum_congr rfl h] at hh
    simp only [Finset.sum_const,Nat.nsmul_eq_mul] at hh
    omega
  · intro h v hv
    have hs (u : V) (hu : u ∈ R) : 2 ≤ subdegree G (inside G R) u := hR.2.2 u hu
    by_contra hh'
    have hsum := Finset.sum_le_sum (s := R.erase v) (f := fun _ => 2)
      (g := fun w => subdegree G (inside G R) w) (fun u hu => hs _ (Finset.mem_of_mem_erase hu))
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at hsum
    change (R.erase v).card * 2 ≤ ∑ w ∈ R.erase v, subdegree G (inside G R) w at hsum
    have hc := Finset.card_erase_add_one hv
    have hd := Finset.sum_erase_add (f := fun w => subdegree G (inside G R) w) R hv
    change (∑ w ∈ R.erase v, subdegree G (inside G R) w) + subdegree G (inside G R) v =
      (∑ w ∈ R, subdegree G (inside G R) w) at hd
    rw [hh,h] at hd
    have := hs v hv
    omega

theorem cross_degree_sum (R I : Finset V) (hi : I ⊆ R) :
    ∑ v ∈ I, subdegree G (inside G R) v =
      2 * (inside G I).card + (cross G I (R \ I)).card := by
  classical
  have split : I ∪ (R \ I) = R := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h|⟨h,_⟩); exact hi h; exact h
    · intro h; by_cases hv : v ∈ I; exact Or.inl hv; exact Or.inr ⟨h,hv⟩
  let f := fun e => (I ∩ G.ends e).card
  have hf : (∑ v ∈ I, subdegree G (inside G R) v) = ∑ e ∈ inside G R,f e := by
    calc
      _ = ∑ v ∈ I, ∑ e ∈ inside G R, if v ∈ G.ends e then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← Finset.sum_filter]
        have hset : (inside G R).filter (fun e => v ∈ G.ends e) = inside G R ∩ ports G v := by
          ext e
          simp [ports]
        rw [hset]
        simp [subdegree]
      _ = ∑ e ∈ inside G R, ∑ v ∈ I, if v ∈ G.ends e then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.sum_filter]
        simp [f,Finset.filter_mem_eq_inter]
  have H (e : E) (he : e ∈ inside G R) :
      f e = (if e ∈ inside G I then 2 else 0) +
              (if e ∈ cross G I (R \ I) then 1 else 0) := by
    have heR := (mem_inside_iff_endpoints G).mp he
    have hcap : f e ≤ 2 := by
      have hh := Finset.card_le_card (Finset.inter_subset_right : I ∩ G.ends e ⊆ G.ends e)
      rw [G.loopless] at hh
      exact hh
    have hi0 : f e = 2 ↔ e ∈ inside G I := by simp [f,inside]
    have hi1 : f e = 0 ↔ e ∈ inside G (R \ I) := by
      rw [mem_inside_iff_endpoints]
      constructor
      · intro hz v hv
        refine Finset.mem_sdiff.mpr ⟨heR hv,?_⟩
        intro hi
        have hmem := Finset.mem_inter.mpr ⟨hi,hv⟩
        have hzero : (I ∩ G.ends e) = ∅ := Finset.card_eq_zero.mp hz
        exact Finset.not_mem_empty _ (hzero ▸ hmem)
      · intro hz
        apply Finset.card_eq_zero.mpr
        exact Finset.eq_empty_iff_forall_not_mem.mpr (fun v hm =>
          (Finset.mem_sdiff.mp (hz (Finset.mem_inter.mp hm).2)).2 (Finset.mem_inter.mp hm).1)
    have hC : e ∈ cross G I (R \ I) ↔ f e ≠ 2 ∧ f e ≠ 0 := by
      simp [cross,split,he,hi0,hi1]
    by_cases h0 : f e = 0
    · simp [h0,← hi0,hC]
    by_cases h2 : f e = 2
    · simp [h2,← hi0,hC]
    have h1 : f e = 1 := by omega
    simp [h1,← hi0,hC]
  have hiR := internal_mono G hi
  have hCR : cross G I (R \ I) ⊆ inside G R := by
    intro e he
    rw [cross,split] at he
    exact (Finset.mem_sdiff.mp he).1
  rw [hf,Finset.sum_congr rfl H,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hiR,
    Finset.inter_eq_right.mpr hCR]
  simp [Nat.mul_comm]

theorem cross_count_eq_difference (R I : Finset V) (hi : I ⊆ R) :
    (inside G R).card = (inside G I).card + (inside G (R \ I)).card +
      (cross G I (R \ I)).card := by
  have hU : I ∪ (R \ I) = R := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h|⟨h,_⟩); exact hi h; exact h
    · intro h; by_cases hv : v ∈ I; exact Or.inl hv; exact Or.inr ⟨h,hv⟩
  have hh : Disjoint (inside G I) (inside G (R \ I)) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [G.loopless]; decide : 0 < (G.ends e).card)
    exact (Finset.mem_sdiff.mp ((mem_inside_iff_endpoints G).mp hf hv)).2
           ((mem_inside_iff_endpoints G).mp he hv)
  have hsub : inside G I ∪ inside G (R \ I) ⊆ inside G R :=
    Finset.union_subset (internal_mono G hi) (internal_mono G Finset.sdiff_subset)
  unfold cross
  rw [hU, Finset.card_sdiff hsub, Finset.card_union_of_disjoint hh]
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hh] at this
  omega

theorem crossing_classification {r : V → ℝ} (hr : ∀ v, 0 < r v)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    {R I : Finset V} (hR : Saturated G r R) (hI : I ⊆ R)
    (path : (inside G I).card + 1 = I.card) (Ipos : I.Nonempty)
    (lo : 2 ≤ I.card) (out : (R \ I).Nonempty)
    (port : ∀ v ∈ I, subdegree G (inside G R) v ≤ subdegree G (inside G I) v + 1) :
    let t := (cross G I (R \ I)).card
    2 ≤ t ∧ t ≤ I.card ∧ (Cycle G R ↔ t = 2) := by
  dsimp only
  have hdeg := cross_degree_sum G R I hI
  have hIdeg := subgraph_handshake G I (inside G I) (Finset.Subset.refl _)
  have hlo := Finset.sum_le_sum (s := I) (f := fun _ => 2)
    (g := fun v => subdegree G (inside G R) v) (fun v hv => hR.2.1.2.2 v (hI hv))
  have hhi := Finset.sum_le_sum (s := I) (f := fun v => subdegree G (inside G R) v)
    (g := fun v => subdegree G (inside G I) v + 1) port
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at hlo
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,hIdeg] at hhi
  change I.card * 2 ≤ (∑ v ∈ I, subdegree G (inside G R) v) at hlo
  change (∑ v ∈ I, subdegree G (inside G R) v) ≤ 2*(inside G I).card + I.card * 1 at hhi
  rw [hdeg] at hlo hhi
  refine ⟨by omega,by omega,?_⟩
  constructor
  · intro h
    have hh : (∑ v ∈ I, subdegree G (inside G R) v) = ∑ _v ∈ I, (2:ℕ) :=
      Finset.sum_congr rfl (fun v hv => h v (hI hv))
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at hh
    omega
  · intro ht
    let O := R \ I
    have hno : (inside G O).card < O.card := by
      apply Nat.lt_of_not_ge
      intro h
      obtain ⟨U, _, hU, _, heq⟩ := connected_core_or_whole G r hr O out h
      have hOc : 6 ≤ cost G r O := by
        rcases heq with rfl | hc
        · exact budget _ hU
        · exact le_of_lt ((budget _ hU).trans_lt hc)
      have hd := cost_inter_union G r I O
      have hU' : I ∪ O = R := by
        ext v
        simp only [O,Finset.mem_union,Finset.mem_sdiff]
        constructor
        · rintro (hh|⟨hh,_⟩); exact hI hh; exact hh
        · intro hh; by_cases hv : v ∈ I; exact Or.inl hv; exact Or.inr ⟨hh,hv⟩
      have hI' : I ∩ O = ∅ := by ext v; simp [O]
      rw [hU',hI',hR.2.2,ht] at hd
      have hzero : cost G r (∅ : Finset V) = 0 := by
        simp [cost,cut]
      rw [hzero] at hd
      norm_num at hd
      have hpos : 0 < ∑ v ∈ I, r v := Finset.sum_pos (fun v _ => hr v) Ipos
      have hIC := M06.V73.cost_count G r I
      have hpath : ((inside G I).card : ℝ) + 1 = I.card := by exact_mod_cast path
      have hoff : (2 : ℝ) ≤ I.card := by exact_mod_cast lo
      linarith
    have hOcard := Finset.card_sdiff hI
    have hRc := cross_count_eq_difference G R I hI
    have hIle := Finset.card_le_card hI
    have hRlower := (subgraph_handshake G R (inside G R) (Finset.Subset.refl _))
    have hRl := Finset.sum_le_sum (s := R) (f := fun _ => 2) (g := fun v => subdegree G (inside G R) v) hR.2.1.2.2
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at hRl
    change R.card*2 ≤ ∑ v ∈ R, subdegree G (inside G R) v at hRl
    rw [hRlower] at hRl
    apply (cycle_iff_edgecount G hR.2.1).mpr
    change (inside G (R \ I)).card < (R \ I).card at hno
    omega

end M06.V74
