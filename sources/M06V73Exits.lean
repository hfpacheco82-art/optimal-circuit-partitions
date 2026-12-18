import M06V73Local

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core

namespace M06.V73
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem port_in_inter (I : Finset V) (v w : V) (e : E) (he : G.ends e = {v,w})
    (hv : v ∈ I) (hw : w ∈ I) : e ∈ inside G I ∩ ports G v := by
  apply Finset.mem_inter.mpr
  refine ⟨(mem_inside_iff_endpoints G).mpr ?_, (mem_ports G v e).mpr ?_⟩
  · rw [he,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hv,hw⟩
  · simp [he]

theorem degree_pair_exits (I : Finset V) (v a b c : V) (ea eb ec : E)
    (pa : G.ends ea = {v,a}) (pb : G.ends eb = {v,b}) (pc : G.ends ec = {v,c})
    (hab : ea ≠ eb) (hac : ea ≠ ec) (hbc : eb ≠ ec)
    (hv : v ∈ I) (ha : a ∈ I) (hb : b ∉ I) (hc : c ∉ I) :
    subdegree G (inside G I) v = 1 := by
  have H : ({ea,eb,ec} : Finset E) = ports G v := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_ports,pa,pb,pc]
    · have hnot : ea ∉ ({eb,ec} : Finset E) := by simp [hab,hac]
      have hh : (ports G v).card = 3 := G.cubic v
      rw [hh,Finset.card_insert_of_not_mem hnot,Finset.card_pair hbc]
  change (inside G I ∩ ports G v).card = 1
  suffices hh : inside G I ∩ ports G v = {ea} by simp [hh]
  ext e
  constructor
  · intro hm
    have hi := (mem_inside_iff_endpoints G).mp (Finset.mem_inter.mp hm).1
    have hp := (Finset.mem_inter.mp hm).2
    rw [← H] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · simp
    · exact False.elim (hb (hi (by simp [pb])))
    · exact False.elim (hc (hi (by simp [pc])))
  · intro h
    obtain rfl := Finset.mem_singleton.mp h
    exact port_in_inter G I v a e pa hv ha

theorem triple_inside_empty (I J : Finset V) (v a : V) (e : E)
    (hJI : J ⊆ I) (hv : v ∈ J) (ha : a ∈ I) (han : a ∉ J)
    (he : G.ends e = {v,a}) (hd : subdegree G (inside G I) v = 1)
    (hcard : I.card ≤ 3) : inside G J = ∅ := by
  have hcardJ : J.card ≤ 2 := by
    have h := Finset.card_le_card ((Finset.insert_subset_iff.mpr ⟨ha,hJI⟩) :
      insert a J ⊆ I)
    rw [Finset.card_insert_of_not_mem han] at h
    omega
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro f hf
  have hfJ := (mem_inside_iff_endpoints G).mp hf
  have hEq : G.ends f = J :=
    Finset.eq_of_subset_of_card_le hfJ (by rw [G.loopless]; exact hcardJ)
  have heP : e ∈ inside G I ∩ ports G v := port_in_inter G I v a e he (hJI hv) ha
  have hfP : f ∈ inside G I ∩ ports G v := Finset.mem_inter.mpr
    ⟨internal_mono G hJI hf,(mem_ports G v f).mpr (hEq ▸ hv)⟩
  have hef : e = f := by
    exact Finset.card_le_one.mp (show (inside G I ∩ ports G v).card ≤ 1 from hd.le) e heP f hfP
  apply han
  have : a ∈ G.ends e := by simp [he]
  exact hfJ (hef ▸ this)

/-- Formulate the local v73 result directly for three exits at a cubic
vertex, with only membership witnesses and graph eligibility as hypotheses. -/
theorem three_exits_bound (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (A B C : Finset V) (v a b c : V) (ea eb ec : E)
    (pa : G.ends ea = {v,a}) (pb : G.ends eb = {v,b}) (pc : G.ends ec = {v,c})
    (hab : ea ≠ eb) (hac : ea ≠ ec) (hbc : eb ≠ ec)
    (hA : eligible G A) (hB : eligible G B) (hC : eligible G C)
    (hsa : cost G r A = 6) (hsb : cost G r B = 6) (hsc : cost G r C = 6)
    (hva : v ∈ A) (hvb : v ∈ B) (hvc : v ∈ C)
    (ha : a ∈ A ∩ B) (han : a ∉ C)
    (hb : b ∈ A ∩ C) (hbn : b ∉ B)
    (hc : c ∈ B ∩ C) (hcn : c ∉ A) :
    2 * r v + r a + r b + r c ≤ 1 / 2 ∧
    (2 * r v + r a + r b + r c = 1 / 2 →
      A ∩ B = {v,a} ∧ A ∩ C = {v,b} ∧ B ∩ C = {v,c}) := by
  have hvab : v ∈ A ∩ B := Finset.mem_inter.mpr ⟨hva,hvb⟩
  have hvac : v ∈ A ∩ C := Finset.mem_inter.mpr ⟨hva,hvc⟩
  have hvbc : v ∈ B ∩ C := Finset.mem_inter.mpr ⟨hvb,hvc⟩
  have hdab := degree_pair_exits G (A ∩ B) v a b c ea eb ec pa pb pc hab hac hbc hvab ha
    (fun h => hbn (Finset.mem_inter.mp h).2) (fun h => hcn (Finset.mem_inter.mp h).1)
  have hdac := degree_pair_exits G (A ∩ C) v b a c eb ea ec pb pa pc hab.symm hbc hac hvac hb
    (fun h => han (Finset.mem_inter.mp h).2) (fun h => hcn (Finset.mem_inter.mp h).1)
  have hdbc := degree_pair_exits G (B ∩ C) v c a b ec ea eb pc pa pb hac.symm hbc.symm hab hvbc hc
    (fun h => han (Finset.mem_inter.mp h).2) (fun h => hbn (Finset.mem_inter.mp h).1)
  have eab := eligible_union G A B hA hB ⟨v,hvab⟩
  obtain ⟨pab,_⟩ := pair_intersection G r hr budget A B v hvab hdab hsa hsb (budget _ eab)
  have hcard : (A ∩ B).card ≤ 3 := by rcases pab with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have hjf := triple_inside_empty G (A ∩ B) ((A ∩ B) ∩ C) v a ea
    Finset.inter_subset_left (Finset.mem_inter.mpr ⟨hvab,hvc⟩) ha
    (fun h => han (Finset.mem_inter.mp h).2) pa hdab hcard
  exact local_bound_and_tight G r hr budget A B C v a b c hA hB hC hsa hsb hsc
    hva hvb hvc ha han hb hbn hc hcn hdab hdac hdbc hjf

#print axioms M06.V73.three_exits_bound
end M06.V73
