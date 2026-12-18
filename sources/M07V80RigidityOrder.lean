import M07V80OrderCount
import M07V80Rigidity

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace TIR2.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)
variable {f : V → ℕ} {s u t : V} (o : Bipolar G f s u t)

noncomputable def J (f : V → ℕ) : Finset V := Finset.univ.filter fun v => (earlier G f v).card = 2
noncomputable def E1 (f : V → ℕ) : Finset E := Finset.univ.filter fun e => ∃ v ∈ J G f, e ∈ later G f v

include o

theorem later_tail_iff (e : E) (x y : V) (hne : x ≠ y) (ends : G.ends e = {x,y}) :
    e ∈ later G f x ↔ f x < f y := by
  have hn := fun h : f x = f y => hne (o.inj h)
  simp only [later,Finset.mem_sdiff,earlier_spec,mem_ports,ends,
    Finset.mem_insert,Finset.mem_singleton,true_or,true_and]
  push_neg
  constructor
  · intro h
    exact lt_of_le_of_ne (h y (Or.inr rfl)) hn
  · intro h v hv
    rcases hv with rfl | rfl
    · exact le_rfl
    · exact h.le

theorem tail_unique (e : E) : ∃! v, e ∈ later G f v := by
  obtain ⟨x,y,hne,ends⟩ := Finset.card_eq_two.mp (G.loopless e)
  wlog hxy : f x < f y generalizing x y
  · have hyx : f y < f x := lt_of_le_of_ne (le_of_not_gt hxy) (fun h => hne (o.inj h.symm))
    exact this y x hne.symm (by rwa [Finset.pair_comm]) hyx
  refine ⟨x,(later_tail_iff G o e x y hne ends).mpr hxy,?_⟩
  intro v hv
  have he := (mem_ports G v e).mp (Finset.mem_sdiff.mp hv).1
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with hh | hh
  · exact hh
  · subst v
    exact (not_lt_of_ge hxy.le ((later_tail_iff G o e y x hne.symm (by rwa [Finset.pair_comm])).mp hv)).elim

theorem later_weight_partition (A : Finset V) (h : E → ℝ) :
    (∑ v ∈ A,∑ e ∈ later G f v,h e) =
      ∑ e, if (∃ v ∈ A,e ∈ later G f v) then h e else 0 := by
  classical
  -- Rewrite the inner sum through the incidence matrix and sum by edge.
  have hf (v : V) : (later G f v) = Finset.univ.filter (fun e => e ∈ later G f v) := by ext e; simp
  have hs (v : V) : (∑ e ∈ later G f v,h e) = ∑ e, if e ∈ later G f v then h e else 0 := by
    rw [← Finset.sum_filter, ← hf v]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨v,hv,hu⟩ := tail_unique G o e
  by_cases hvA : v ∈ A
  · rw [if_pos ⟨v,hvA,hv⟩,Finset.sum_eq_single_of_mem v hvA]
    · simp [hv]
    · intro w hw hne
      simp [show e ∉ later G f w from fun he => hne (hu w he)]
  · have hn : ¬∃ w ∈ A,e ∈ later G f w := by
      rintro ⟨w,hw,he⟩
      exact hvA (hu w he ▸ hw)
    rw [if_neg hn]
    exact Finset.sum_eq_zero (fun w hw => if_neg (fun he => hvA (hu w he ▸ hw)))

theorem source_earlier_empty : earlier G f s = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨_,v,_,h⟩ := (earlier_spec G f).mp he
  by_cases hv : v = s
  · subst v; exact (lt_irrefl _) h
  · exact (not_lt_of_ge (o.first v hv).le) h

theorem sink_later_empty : later G f t = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro e he
  have ht := (mem_ports G t e).mp (Finset.mem_sdiff.mp he).1
  obtain ⟨a,b,hab,hends⟩ := Finset.card_eq_two.mp (G.loopless e)
  simp only [hends,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · have H := (later_tail_iff G o e t b hab hends).mp he
    exact (not_lt_of_ge (o.last b hab.symm).le) H
  · have H := (later_tail_iff G o e t a hab.symm (by rwa [Finset.pair_comm])).mp he
    exact (not_lt_of_ge (o.last a hab).le) H

theorem interior_class (v : V) (hs : v ≠ s) (ht : v ≠ t) :
    v ∈ W G f ∨ v ∈ J G f := by
  have h1 := Finset.card_pos.mpr (o.source v hs)
  have h2 := Finset.card_pos.mpr (o.sink v ht)
  have hc := card_earlier_later G f v
  simp only [W,J,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem source_not_middle : s ∉ W G f ∧ s ∉ J G f := by
  simp [W,J,source_earlier_empty G o]

theorem sink_not_middle : t ∉ W G f ∧ t ∉ J G f := by
  have h := card_earlier_later G f t
  rw [sink_later_empty G o,Finset.card_empty,zero_add] at h
  simp [W,J,h]

omit o in
theorem disjoint_W_J : Disjoint (W G f) (J G f) := by
  apply Finset.disjoint_left.mpr
  simp only [W,J,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem W_J_count :
    (W G f).card + (J G f).card + 2 = Fintype.card V := by
  have heq : (W G f ∪ J G f) ∪ {s,t} = Finset.univ := by
    ext v
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_univ,iff_true]
    by_cases hs : v = s
    · exact Or.inr (Or.inl hs)
    · by_cases ht : v = t
      · exact Or.inr (Or.inr ht)
      · exact Or.inl (interior_class G o v hs ht)
  have hd : Disjoint (W G f ∪ J G f) ({s,t} : Finset V) := by
    apply Finset.disjoint_left.mpr
    intro v hv hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · simpa [Finset.mem_union,source_not_middle G o] using hv
    · simpa [Finset.mem_union,sink_not_middle G o] using hv
  rw [← Finset.card_univ,← heq,Finset.card_union_of_disjoint hd,
    Finset.card_union_of_disjoint (disjoint_W_J G)]
  simp [o.st]

theorem weighted_partition (h : E → ℝ) :
    (∑ e ∈ ports G s, h e) +
      (∑ v ∈ W G f, ∑ e ∈ later G f v,h e) =
      (∑ e,h e) - ∑ e ∈ E1 G f,h e := by
  classical
  let g (v : V) : ℝ := ∑ e ∈ later G f v,h e
  have HA := later_weight_partition G o (Finset.univ : Finset V) h
  have HJ := later_weight_partition G o (J G f) h
  simp only [Finset.mem_univ,true_and] at HA
  have Htail (e : E) : ∃ v,e ∈ later G f v := (tail_unique G o e).exists
  simp_rw [if_pos (Htail _)] at HA
  rw [← Finset.sum_filter] at HJ
  change (∑ v∈J G f,g v) = ∑ e∈E1 G f,h e at HJ
  change (∑ v,g v) = _ at HA
  have Hterm (v : V) : g v = (if v=s then ∑ e∈ports G s,h e else 0) +
      (if v∈W G f then g v else 0) + (if v∈J G f then g v else 0) := by
    by_cases hv : v = s
    · subst v
      simp [g,later,source_earlier_empty G o,(source_not_middle G o).1,(source_not_middle G o).2]
    · by_cases ht : v = t
      · subst v
        simp [hv,g,sink_later_empty G o,(sink_not_middle G o).1,(sink_not_middle G o).2]
      · rcases interior_class G o v hv ht with H|H
        · have hn := Finset.disjoint_left.mp (disjoint_W_J G) H
          simp [hv,H,hn]
        · have hn : v ∉ W G f := fun hW => Finset.disjoint_left.mp (disjoint_W_J G) hW H
          simp [hv,H,hn]
  have HS : (∑ v, g v) = (∑ e∈ports G s,h e) +
      (∑ v∈W G f,g v) + ∑ v∈J G f,g v := by
    conv_lhs => arg 2; ext v; rw [Hterm v]
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [← Finset.sum_filter,← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  change _ + (∑ v∈W G f,g v) = _
  linarith


omit o in
theorem J_later_card {v : V} (hv : v ∈ J G f) : (later G f v).card = 1 := by
  have hc := (Finset.mem_filter.mp hv).2
  have h := card_earlier_later G f v
  omega

omit o in
theorem W_later_card {v : V} (hv : v ∈ W G f) : (later G f v).card = 2 := by
  have hc := (Finset.mem_filter.mp hv).2
  have h := card_earlier_later G f v
  omega

theorem card_E1 : (E1 G f).card = (J G f).card := by
  have h := later_weight_partition G o (J G f) (fun _ => 1)
  have s (v : V) (hv : v∈J G f) : (∑ e ∈ later G f v,(1 : ℝ)) = 1 := by
    simp [J_later_card G hv]
  rw [← Finset.sum_filter,Finset.sum_congr rfl s] at h
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h.symm

theorem W_count : 2 * ((W G f).card + 1) = Fintype.card V := by
  have h := weighted_partition G o (fun _ => 1)
  have hlocal (v : V) (hv : v∈W G f) : (∑ e ∈ later G f v,(1 : ℝ)) = 2 := by
    simp [W_later_card G hv]
  rw [Finset.sum_congr rfl hlocal] at h
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,
    show (ports G s).card=3 from G.cubic s, Nat.cast_ofNat,card_E1 G o] at h
  have h2 := M07.V80.sum_port_weights (G := G) (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,
    show ∀ v, (ports G v).card=3 from G.cubic, Nat.cast_ofNat] at h2
  have hc : ((W G f).card : ℝ) + (J G f).card + 2 = Fintype.card V := by
    exact_mod_cast W_J_count G o
  have H : 2 * ((W G f).card + 1 : ℝ) = Fintype.card V := by linarith
  exact_mod_cast H

theorem card_J_twice : 2 * ((J G f).card + 1) = Fintype.card V := by
  have h := W_count G o
  have H := W_J_count G o
  omega

theorem terminal_in_E1 (e : E) (ends : G.ends e = {u,t}) : e ∈ E1 G f := by
  have hu := (later_tail_iff G o e u t o.ut ends).mpr (o.last u o.ut)
  have hl : later G f u = {e} := by
    apply Finset.eq_of_subset_of_card_le _ _
    · intro a ha
      have huu := (mem_ports G u a).mp (Finset.mem_sdiff.mp ha).1
      obtain ⟨x,y,hne,hends⟩ := Finset.card_eq_two.mp (G.loopless a)
      have hu' : u = x ∨ u = y := by simpa [hends] using huu
      obtain ⟨z,huz,hends⟩ : ∃ z, u ≠ z ∧ G.ends a = {u,z} := by
        rcases hu' with hx | hy
        · exact ⟨y,hx ▸ hne,by rwa [hx]⟩
        · exact ⟨x,hy ▸ hne.symm,by rw [hy,Finset.pair_comm,hends]⟩
      have hh := (later_tail_iff G o a u z huz hends).mp ha
      have ht : z = t := by
        by_contra ht
        exact (not_lt_of_ge (o.penult z ht huz.symm).le) hh
      exact Finset.mem_singleton.mpr (G.simple (by rw [hends,ht,ends]))
    · exact Finset.card_pos.mpr ⟨e,hu⟩
  have hc := card_earlier_later G f u
  rw [hl,Finset.card_singleton] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hu⟩

noncomputable def orderWitness (e : E) (ends : G.ends e = {u,t})
    (hn : 6 ≤ Fintype.card V) : M07.V80.OrderWitness G := by
  classical
  have hb (v : V) (hv : v ∈ W G f) : (earlier G f v).Nonempty :=
    Finset.card_pos.mp (by have := (Finset.mem_filter.mp hv).2; omega)
  let prev (v : V) := if hv : v ∈ W G f then (hb v hv).choose else e
  have hp (v : V) (hv : v ∈ W G f) : prev v ∈ earlier G f v := by
    rw [show prev v=(hb v hv).choose by simp [prev,hv]]
    exact (hb v hv).choose_spec
  refine ⟨s,W G f,prev,E1 G f,fun v hv => earlier_sub G f v (hp v hv),W_count G o,?_,?_,?_⟩
  · rw [card_E1 G o]
    have h := card_J_twice G o
    omega
  · exact fun S hS => first_attribution G f o prev hp S hS.1 hS.2.2
  · intro h
    have H (v : V) (hv : v∈W G f) : (∑ e∈ports G v,h e) - h (prev v) =
        ∑ e∈later G f v,h e := by
      have hset : earlier G f v = {prev v} := Finset.card_eq_one.mp ((Finset.mem_filter.mp hv).2) |>.elim
        (fun a ha => by
          have h : prev v = a := by simpa [ha] using hp v hv
          rw [h,ha])
      rw [later,hset,← Finset.erase_eq]
      have hmem := earlier_sub G f v (hp v hv)
      have hsum := Finset.sum_erase_add (f := h) (ports G v) hmem
      linarith
    rw [Finset.sum_congr rfl H]
    exact weighted_partition G o h

theorem terminal_in_orderWitness (e : E) (ends : G.ends e = {u,t})
    (hn : 6 ≤ Fintype.card V) : e ∈ (orderWitness G o e ends hn).E1 := terminal_in_E1 G o e ends

#print axioms later_tail_iff
#print axioms tail_unique
#print axioms later_weight_partition
#print axioms source_earlier_empty
#print axioms sink_later_empty
#print axioms interior_class
#print axioms source_not_middle
#print axioms sink_not_middle
#print axioms disjoint_W_J
#print axioms W_J_count
#print axioms weighted_partition
#print axioms J_later_card
#print axioms W_later_card
#print axioms card_E1
#print axioms W_count
#print axioms card_J_twice
#print axioms terminal_in_E1
#print axioms orderWitness
#print axioms terminal_in_orderWitness

end TIR2.V80
