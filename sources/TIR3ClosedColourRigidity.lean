import TIR3PhysicalPortGraph
import TIR3PaletteLocalBridge
import Mathlib.Tactic

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph
namespace TIR3.ClosedColourRigidity
set_option linter.unusedSectionVars false

theorem corner_nonzero : ∀ a : Mask, a.2.2.2 = false → a ≠ zeroMask →
    ∃ j : Fin 3, selected a j.castSucc = true := by decide

theorem corner_two_ports : ∀ a : Mask, a.2.2.2 = false → a ≠ zeroMask →
    a ≠ (true,true,true,false) → t a = 2 := by decide

theorem single_corner_flag : ∀ (a : Mask) (j i : Fin 3), j ≠ i →
    a.2.2.2 = false →
    (∀ k : Fin 3, selected a k.castSucc = decide (k = j)) → flagAt a i = true := by decide

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (S : Finset V)
variable (m : C → V → Mask)

theorem active_nonzero (a : V → Mask)
    {v : V} {e : E} (he : e ∈ localActive L a v) : a v ≠ zeroMask := by
  intro hz
  have hh : (localActive L a v).card = 0 := by rw [local_active_card, hz]; rfl
  have hp := card_pos.mpr ⟨e,he⟩
  omega

theorem each_colour_at_least_three
    (coh : ∀ c, coherent L (m c))
    (noStar : ∀ c v, (m c v).2.2.2 = false)
    (noTrio : ∀ c v, m c v ≠ (true,true,true,false))
    (outside : ∀ c v, v ∉ S → m c v = zeroMask)
    (nonempty : ∀ c, ∃ v, m c v ≠ zeroMask) (c : C) :
    3 ≤ (S.filter fun v => m c v ≠ zeroMask).card := by
  obtain ⟨u,hu⟩ := nonempty c
  have hc : (localActive L (m c) u).card = 2 := by
    rw [local_active_card,corner_two_ports _ (noStar c u) hu (noTrio c u)]
  obtain ⟨e,he,f,hf,hef⟩ := one_lt_card.mp (show 1 < (localActive L (m c) u).card by omega)
  obtain ⟨i,hi⟩ := port_onto L u e ((mem_ports G u e).mpr (local_active_end L _ _ he))
  obtain ⟨j,hj⟩ := port_onto L u f ((mem_ports G u f).mpr (local_active_end L _ _ hf))
  have hij : i ≠ j := fun h => hef (hi.symm.trans (h ▸ hj))
  let v := other L u i
  let w := other L u j
  have hv : v ≠ u := (other_spec L u i).2
  have hw : w ≠ u := (other_spec L u j).2
  have hvw : v ≠ w := fun h => hij (other_injective L u h)
  have he' : e ∈ localActive L (m c) v :=
    (coh c e u (local_active_end L _ _ he) v (hi ▸ (other_spec L u i).1)).mp he
  have hf' : f ∈ localActive L (m c) w :=
    (coh c f u (local_active_end L _ _ hf) w (hj ▸ (other_spec L u j).1)).mp hf
  have sat (x : V) (hx : m c x ≠ zeroMask) : x ∈ S.filter (fun v => m c v ≠ zeroMask) :=
    mem_filter.mpr ⟨Classical.byContradiction (fun h => hx (outside c x h)),hx⟩
  have ht : ({u,v,w} : Finset V) ⊆ S.filter (fun x => m c x ≠ zeroMask) :=
    insert_subset_iff.mpr ⟨sat u hu,insert_subset_iff.mpr
      ⟨sat v (active_nonzero L _ he'),singleton_subset_iff.mpr (sat w (active_nonzero L _ hf'))⟩⟩
  have hcard := card_le_card ht
  simpa [hv.symm,hw.symm,hvw] using hcard

private theorem three_or_less (w : Fin 3 → C) : ((univ : Finset (Fin 3)).image w).card ≤ 3 := by
  have h := card_image_le (s := (univ : Finset (Fin 3))) (f := w)
  simpa using h

/-- Global counting for a star-free, trio-free closed component, then
propagation to the opening. The mathematical component extraction from
the optimal partition is separate. -/
theorem closed_nontrio_impossible
    (bc : Biconn (Adjacent G)) (q : E) {s t : V} (hend : G.ends q = {s,t})
    (nS : S.Nonempty) (bal : Fintype.card C = S.card)
    (own : {v // v ∈ S} → Fin 3 → C)
    (own_spec : ∀ v j c, selected (m c v.val) j.castSucc = true ↔ own v j = c)
    (coh : ∀ c, coherent L (m c))
    (noStar : ∀ c v, (m c v).2.2.2 = false)
    (noTrio : ∀ c v, m c v ≠ (true,true,true,false))
    (outside : ∀ c v, v ∉ S → m c v = zeroMask)
    (nonempty : ∀ c, ∃ v, m c v ≠ zeroMask)
    (closed : ∀ c, q ∉ localActive L (m c) s) :
    False := by
  classical
  let pal (v : {x // x ∈ S}) := (univ : Finset (Fin 3)).image (own v)
  have present (v : {x // x ∈ S}) (c : C) : c ∈ pal v ↔ m c v.val ≠ zeroMask := by
    constructor
    · intro h
      obtain ⟨j,_,hj⟩ := mem_image.mp h
      have hh := (own_spec v j c).mpr hj
      intro hz
      rw [hz] at hh
      have hz' : ∀ i : Fin 4, selected zeroMask i = false := by decide
      rw [hz'] at hh
      contradiction
    · intro h
      obtain ⟨j,hj⟩ := corner_nonzero _ (noStar c v.val) h
      exact mem_image.mpr ⟨j,mem_univ _,(own_spec v j c).mp hj⟩
  have colour_count (c : C) :
      3 ≤ ((univ : Finset {x // x ∈ S}).filter fun v => c ∈ pal v).card := by
    have hm : ((univ : Finset {x // x ∈ S}).filter fun v => c ∈ pal v).map
        (Function.Embedding.subtype (fun x => x ∈ S)) = S.filter fun v => m c v ≠ zeroMask := by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
        exact mem_filter.mpr ⟨w.property,(present w c).mp (mem_filter.mp hw).2⟩
      · intro hv
        obtain ⟨hs,hn⟩ := mem_filter.mp hv
        refine mem_map.mpr ⟨⟨v,hs⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        exact (present ⟨v,hs⟩ c).mpr hn
    rw [← card_map (f := Function.Embedding.subtype (fun x => x ∈ S)),hm]
    exact each_colour_at_least_three L S m coh noStar noTrio outside nonempty c
  have upper (v : {x // x ∈ S}) : (pal v).card ≤ 3 := three_or_less (own v)
  have total : (∑ v, (pal v).card) =
      ∑ c : C, ((univ : Finset {x // x ∈ S}).filter fun v => c ∈ pal v).card := by
    calc
      _ = ∑ v : {x // x ∈ S}, ∑ c : C, if c ∈ pal v then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro v _
        rw [sum_boole]
        congr 1
        ext c
        simp
      _ = ∑ c : C, ∑ v : {x // x ∈ S}, if c ∈ pal v then (1 : ℕ) else 0 := sum_comm
      _ = _ := by simp
  have lower : (∑ v : {x // x ∈ S}, (3 : ℕ)) ≤ ∑ v, (pal v).card := by
    rw [total]
    have h := sum_le_sum (s := (univ : Finset C)) (fun c _ => colour_count c)
    simpa [bal,Fintype.card_coe] using h
  have tight (v : {x // x ∈ S}) : (pal v).card = 3 := by
    by_contra! h
    have bad : (∑ v, (pal v).card) < (∑ v : {x // x ∈ S}, (3 : ℕ)) :=
      sum_lt_sum (fun w _ => upper w) ⟨v,mem_univ _,lt_of_le_of_ne (upper v) h⟩
    exact (not_lt_of_ge lower) bad
  have localUses (v : {x // x ∈ S}) (i : Fin 3) : ∃ c, L.port v.val i ∈ localActive L (m c) v.val := by
    let j : Fin 3 := if i = 0 then 1 else 0
    have hj : j ≠ i := by
      by_cases hi : i = 0
      · simp [j,hi]
      · simp [j,hi,Ne.symm hi]
    let c := own v j
    have inj : Function.Injective (own v) := by
      have h := tight v
      change ((univ : Finset (Fin 3)).image (own v)).card = 3 at h
      have h' : (univ.image (own v)).card = (univ : Finset (Fin 3)).card := by simpa using h
      exact fun a b he => card_image_iff.mp h' (mem_univ a) (mem_univ b) he
    have hsel (k : Fin 3) : selected (m c v.val) k.castSucc = decide (k = j) := by
      by_cases he : k = j
      · subst k
        simpa [c] using (own_spec v j c).mpr rfl
      · have ho : own v k ≠ c := fun eq => he (inj eq)
        simpa [he] using Bool.eq_false_iff.mpr (fun hh => ho ((own_spec v k c).mp hh))
    exact ⟨c,(mem_localActive_flag L _ _ _).mpr (single_corner_flag _ j i hj (noStar c v.val) hsel)⟩
  obtain ⟨a,ha⟩ := nS
  letI : Nonempty V := ⟨a⟩
  have allv : ∀ v, v ∈ S :=
    TIR3.PaletteLocalBridge.adjacency_closed (physical G (fun _ => True)) (full_connected L bc)
      (fun v => v ∈ S) ha (by
        intro u v hadj hu
        obtain ⟨_,e,_,hEnd⟩ := hadj
        obtain ⟨i,hi⟩ := port_onto L u e ((mem_ports G u e).mpr (by simp [hEnd]))
        obtain ⟨c,hc⟩ := localUses ⟨u,hu⟩ i
        have hc' : e ∈ localActive L (m c) u := hi ▸ hc
        have hv : e ∈ localActive L (m c) v :=
          (coh c e u (by simp [hEnd]) v (by simp [hEnd])).mp hc'
        exact Classical.byContradiction (fun h => active_nonzero L _ hv (outside c v h)))
  obtain ⟨i,hi⟩ := port_onto L s q ((mem_ports G s q).mpr (by simp [hend]))
  obtain ⟨c,hc⟩ := localUses ⟨s,allv s⟩ i
  exact closed c (hi ▸ hc)

end TIR3.ClosedColourRigidity

#print axioms TIR3.ClosedColourRigidity.each_colour_at_least_three
#print axioms TIR3.ClosedColourRigidity.closed_nontrio_impossible
