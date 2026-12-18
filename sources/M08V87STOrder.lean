import M08V88Graph
import M07V80OrderPath

open TIR2.V57.Geometry TIR2.V80
namespace TIR2.V87.STOrder
open TIR2.V88.Separators

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

structure STPartial (K : Finset V) (f : V → ℕ) (s t : V) : Prop where
  sm : s ∈ K
  tm : t ∈ K
  st : s ≠ t
  inj : ∀ a ∈ K, ∀ b ∈ K, f a = f b → a = b
  first : ∀ v ∈ K, v ≠ s → f s < f v
  last : ∀ v ∈ K, v ≠ t → f v < f t
  preceding : ∀ v ∈ K, v ≠ s → ∃ w ∈ K, Adjacent G w v ∧ f w < f v
  following : ∀ v ∈ K, v ≠ t → ∃ w ∈ K, Adjacent G v w ∧ f v < f w

/-- Each old rank is multiplied by k. All new ranks lie strictly between
the scaled ranks of the earlier attachment and the next old vertex. -/
theorem insert_ST_segment (K M : Finset V) (f g : V → ℕ) {k : ℕ}
    {s t p q : V} (o : STPartial G K f s t)
    (seg : RankedSegment G K M g k p q)
    (hp : p ∈ K) (hq : q ∈ K) (hpq : f p < f q) :
    ∃ f', STPartial G (K ∪ M) f' s t := by
  let f' (v : V) := if v ∈ K then k * f v else k * f p + (g v + 1)
  have hk : 0 < k := by obtain ⟨v,hv⟩ := seg.nonempty; have := seg.below v hv; omega
  have kv {a b : ℕ} (h : a < b) : k * a < k * b := Nat.mul_lt_mul_of_pos_left h hk
  have old {v : V} (hv : v ∈ K) : f' v = k*f v := if_pos hv
  have fresh {v : V} (hv : v ∈ M) : f' v = k*f p+(g v+1) :=
    if_neg (fun h => Finset.disjoint_left.mp seg.disjoint h hv)
  have between {v : V} (hv : v ∈ M) :
      k*f p < f' v ∧ f' v < k*(f p+1) := by
    rw [fresh hv,Nat.mul_add,Nat.mul_one]
    have := seg.below v hv
    omega
  have before {a b : V} (ha : a ∈ K) (hb : b ∈ K) (h : f a < f b) :
      f' a < f' b := by rw [old ha,old hb]; exact kv h
  have above {v a : V} (hv : v ∈ M) (ha : a ∈ K) (h : f p < f a) :
      f' v < f' a := by
    rw [old ha]
    exact (between hv).2.trans_le (Nat.mul_le_mul_left k (by omega))
  have below {v a : V} (hv : v ∈ M) (ha : a ∈ K) (h : f a ≤ f p) :
      f' a < f' v := by
    rw [old ha]
    exact (Nat.mul_le_mul_left k h).trans_lt (between hv).1
  have neword {v w : V} (hv : v ∈ M) (hw : w ∈ M) (h : g v < g w) :
      f' v < f' w := by rw [fresh hv,fresh hw]; omega
  have rank_inj : ∀ a ∈ K∪M, ∀ b ∈ K∪M, f' a = f' b → a = b := by
    intro a ha b hb heq
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · apply o.inj a ha b hb
      rcases lt_trichotomy (f a) (f b) with h|h|h
      · exact ((before ha hb h).ne heq).elim
      · exact h
      · exact ((before hb ha h).ne heq.symm).elim
    · rcases le_or_gt (f a) (f p) with h|h
      · exact ((below hb ha h).ne heq).elim
      · exact ((above hb ha h).ne heq.symm).elim
    · rcases le_or_gt (f b) (f p) with h|h
      · exact ((below ha hb h).ne heq.symm).elim
      · exact ((above ha hb h).ne heq).elim
    · apply seg.inj a ha b hb
      rw [fresh ha,fresh hb] at heq
      omega
  refine ⟨f',⟨Finset.mem_union_left _ o.sm,
    Finset.mem_union_left _ o.tm,o.st,rank_inj,?_,?_,?_,?_⟩⟩
  · intro v hv hne
    rcases Finset.mem_union.mp hv with hv|hv
    · exact before o.sm hv (o.first v hv hne)
    · apply below hv o.sm
      by_cases h : p=s
      · simp [h]
      · exact (o.first p hp h).le
  · intro v hv hne
    rcases Finset.mem_union.mp hv with hv|hv
    · exact before hv o.tm (o.last v hv hne)
    · apply above hv o.tm
      by_contra hn
      push_neg at hn
      exact (not_lt_of_ge hn) (hpq.trans_le (by by_cases h : q=t
                                                · simp [h]
                                                · exact (o.last q hq h).le))
  · intro v hv hn
    rcases Finset.mem_union.mp hv with hv|hv
    · obtain ⟨w,hw,ha,hr⟩ := o.preceding v hv hn
      exact ⟨w,Finset.mem_union_left _ hw,ha,before hw hv hr⟩
    · rcases seg.left v hv with h|⟨w,hw,ha,hr⟩
      · exact ⟨p,Finset.mem_union_left _ hp,h,below hv hp le_rfl⟩
      · exact ⟨w,Finset.mem_union_right _ hw,ha,neword hw hv hr⟩
  · intro v hv hn
    rcases Finset.mem_union.mp hv with hv|hv
    · obtain ⟨w,hw,ha,hr⟩ := o.following v hv hn
      exact ⟨w,Finset.mem_union_left _ hw,ha,before hv hw hr⟩
    · rcases seg.right v hv with h|⟨w,hw,ha,hr⟩
      · exact ⟨q,Finset.mem_union_left _ hq,h,above hv hq hpq⟩
      · exact ⟨w,Finset.mem_union_right _ hw,ha,neword hv hw hr⟩


/-- Two distinct contacts of each unranked component follow merely from
    vertex biconnectivity, not from the stronger cut-3 hypothesis. -/
theorem ear_contacts (bc : Biconn (Adjacent G)) {K : Finset V}
    {s t : V} (hs : s ∈ K) (ht : t ∈ K) (hst : s ≠ t)
    (z : {v : V // v ∉ K}) :
    ∃ (p q : V) (x y : {v : V // v ∉ K}), p ∈ K ∧ q ∈ K ∧ p ≠ q ∧
        Adjacent G x p ∧ Adjacent G y q ∧ OutsideReach G K z x ∧ OutsideReach G K z y := by
  classical
  have one (r : V) (hr : r ∈ K) (w : V) (hw : w ∈ K) (hwr : w ≠ r) :
      ∃ (p : V) (x : {v : V // v ∉ K}), p ∈ K ∧ p ≠ r ∧
        Adjacent G x p ∧ OutsideReach G K z x := by
    by_contra hn
    let P (v : V) : Prop := ∃ x : {v : V // v ∉ K}, x.val = v ∧ OutsideReach G K z x
    have hz : z.val ≠ r := fun h => z.property (h.symm ▸ hr)
    have hstart : P z := ⟨z,rfl,Relation.ReflTransGen.refl⟩
    have hlast : P w := reach_closed (Adjacent G) (bc r z w hz hwr) hstart (by
      intro a b hab ha
      obtain ⟨a',rfl,hreach⟩ := ha
      have hbK : b ∉ K := fun h => hn ⟨b,a',h,hab.2.1,hab.2.2,hreach⟩
      exact ⟨⟨b,hbK⟩,rfl,hreach.tail hab.2.2⟩)
    obtain ⟨x,he,_⟩ := hlast
    exact x.property (he.symm ▸ hw)
  obtain ⟨p,x,hp,_,hpx,hx⟩ := one s hs t ht hst.symm
  by_cases hpS : p = s
  · obtain ⟨q,y,hq,hpq,hqy,hy⟩ := one p hp t ht (fun h => hst (hpS.symm.trans h.symm))
    exact ⟨p,q,x,y,hp,hq,hpq.symm,hpx,hqy,hx,hy⟩
  · obtain ⟨q,y,hq,hpq,hqy,hy⟩ := one p hp s hs (Ne.symm hpS)
    exact ⟨p,q,x,y,hp,hq,hpq.symm,hpx,hqy,hx,hy⟩

theorem grow (bc : Biconn (Adjacent G)) {s t : V} {K : Finset V} {f : V → ℕ}
    (o : STPartial G K f s t) (hK : K ≠ Finset.univ) :
    ∃ L g, K ⊂ L ∧ STPartial G L g s t := by
  classical
  have hk : ¬ (Finset.univ : Finset V) ⊆ K := by
    intro h
    exact hK (Finset.eq_univ_of_forall (fun v => h (Finset.mem_univ v)))
  obtain ⟨z,_,hz⟩ := Finset.not_subset.mp hk
  let z' : {v : V // v ∉ K} := ⟨z,hz⟩
  obtain ⟨p,q,x,y,hp,hq,hpq,hxp,hyq,hx,hy⟩ := ear_contacts G bc o.sm o.tm o.st z'
  have hxy : OutsideReach G K x y := (TIR2.V80.reach_symm G K hx).trans hy
  have growth {v w : V} {a b : {v : V // v ∉ K}} (hv : v∈K) (hw : w∈K)
      (hlt : f v < f w)
      (hva : Adjacent G v a) (hbw : Adjacent G b w) (hab : OutsideReach G K a b) :
      ∃ L g, K ⊂ L ∧ STPartial G L g s t := by
    obtain ⟨n,P,hP,h0,hn,ho⟩ := indexed_outside_path G K hab
    have h0' : Adjacent G v (P 0) := h0.symm ▸ hva
    have hn' : Adjacent G (P n) w := hn.symm ▸ hbw
    let M := imagePoints n P
    have seg : RankedSegment G K M (position n P) (n+2) v w :=
      path_segment G K hP ho h0' hn'
    obtain ⟨g,hg⟩ := insert_ST_segment G K M f (position n P) o seg hv hw hlt
    refine ⟨K∪M,g,?_,hg⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left,fun h => ?_⟩
    obtain ⟨a,ha⟩ := seg.nonempty
    exact (Finset.disjoint_left.mp seg.disjoint (h ▸ Finset.mem_union_right K ha) ha)
  by_cases h : f p < f q
  · exact growth hp hq h (adjacent_symm G hxp) hyq hxy
  · have hn : f q < f p := by
      have hne : f p ≠ f q := fun hEq => hpq (o.inj p hp q hq hEq)
      omega
    exact growth hq hp hn (adjacent_symm G hyq) hxp (TIR2.V80.reach_symm G K hxy)

/-- Classical st-numbering with the terminal edge (st) prescribed:
    the initial edge is enlarged by ears, without requiring the graph
    to remain connected after deletion of both endpoints. -/
theorem exists_st_order (bc : Biconn (Adjacent G)) {s t : V} (st : Adjacent G s t) :
    ∃ f, STPartial G Finset.univ f s t := by
  classical
  let f₀ : V → ℕ := fun v => if v = s then 0 else 1
  let K₀ : Finset V := {s,t}
  have o₀ : STPartial G K₀ f₀ s t := by
    constructor
    · simp [K₀]
    · simp [K₀]
    · exact st.1
    · intro u hu v hv he
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all [f₀, st.1.symm]
    · intro v hv hne
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact (hne rfl).elim
      · simp [f₀, st.1.symm]
    · intro v hv hne
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · simp [f₀, st.1.symm]
      · exact (hne rfl).elim
    · intro v hv hne
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact (hne rfl).elim
      · exact ⟨s,by simp [K₀],st,by simp [f₀,st.1.symm]⟩
    · intro v hv hne
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact ⟨t,by simp [K₀],st,by simp [f₀,st.1.symm]⟩
      · exact (hne rfl).elim
  let F : Finset (Finset V) := Finset.univ.filter fun A => ∃ g, STPartial G A g s t
  have hF : F.Nonempty := ⟨K₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f₀,o₀⟩⟩
  obtain ⟨K,hK,hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨f,o⟩ := (Finset.mem_filter.mp hK).2
  have hKall : K = Finset.univ := by
    by_contra hn
    obtain ⟨L,g,hKL,hg⟩ := grow G bc o hn
    have hL : L ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg⟩
    exact (not_lt_of_ge (hmax L hL)) (Finset.card_lt_card hKL)
  exact ⟨f,hKall ▸ o⟩

end TIR2.V87.STOrder
