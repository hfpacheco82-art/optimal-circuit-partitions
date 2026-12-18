import M08V88Graph
import Mathlib.Combinatorics.SimpleGraph.Path

namespace TIR3.GeneralST
open TIR2.V88.Separators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop)
abbrev OutsideReach (K : Finset V) :=
  Relation.ReflTransGen (fun a b : {v : V // v ∉ K} => adj a.val b.val)
variable (sym : Symmetric adj) (irr : Irreflexive adj)

structure RankedSegment (K M : Finset V) (g : V → ℕ) (k : ℕ) (p q : V) : Prop where
  nonempty : M.Nonempty
  disjoint : Disjoint K M
  below : ∀ v ∈ M, g v + 1 < k
  inj : ∀ a ∈ M, ∀ b ∈ M, g a = g b → a = b
  left : ∀ v ∈ M, adj p v ∨ ∃ w ∈ M, adj w v ∧ g w < g v
  right : ∀ v ∈ M, adj v q ∨ ∃ w ∈ M, adj v w ∧ g v < g w

def outsideSimpleGraph (K : Finset V) : SimpleGraph {v : V // v ∉ K} where
  Adj a b := adj a.val b.val
  symm := fun _ _ h => sym h
  loopless := fun _ h => irr _ h

theorem reach_simple (K : Finset V) {a b : {v : V // v ∉ K}}
    (h : OutsideReach adj K a b) : (outsideSimpleGraph adj sym irr K).Reachable a b := by
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail h e ih => exact ih.trans (SimpleGraph.Adj.reachable (G := outsideSimpleGraph adj sym irr K) e)

include sym in
theorem reach_symm (K : Finset V) {a b : {v : V // v ∉ K}}
    (h : OutsideReach adj K a b) : OutsideReach adj K b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h e ih => exact (Relation.ReflTransGen.single (r := (fun a b : {v : V // v ∉ K} => adj a.val b.val)) (sym e)).trans ih

/-- A simple path indexed by consecutive naturals. -/
structure IndexedPath (n : ℕ) (point : ℕ → V) : Prop where
  inj : ∀ i ≤ n, ∀ j ≤ n, point i = point j → i = j
  adj : ∀ i < n, adj (point i) (point (i+1))

include sym irr in
theorem indexed_outside_path (K : Finset V) {a b : {v : V // v ∉ K}}
    (h : OutsideReach adj K a b) :
    ∃ n point, IndexedPath adj n point ∧ point 0 = a.val ∧ point n = b.val ∧
      ∀ i, point i ∉ K := by
  obtain ⟨p,hp⟩ := (reach_simple adj sym irr K h).exists_isPath
  refine ⟨p.length,fun i => (p.getVert i).val,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i hi j hj he
    have hi' : i < p.support.length := by rw [p.length_support]; omega
    have hj' : j < p.support.length := by rw [p.length_support]; omega
    have vertex (i : ℕ) (hi : i ≤ p.length) (hi' : i < p.support.length) :
        p.getVert i = p.support[i] := by
      have hh := p.getVert_eq_support_get? hi
      simpa only [List.getElem?_eq_getElem hi',Option.some.injEq] using hh
    apply (hp.support_nodup.getElem_inj_iff (hi:=hi') (hj:=hj')).mp
    rw [← vertex i hi hi',← vertex j hj hj']
    exact Subtype.ext he
  · intro i hi
    exact p.adj_getVert_succ hi
  · simp [SimpleGraph.Walk.getVert_zero]
  · simp [SimpleGraph.Walk.getVert_length]
  · intro i
    exact (p.getVert i).property

noncomputable def imagePoints (n : ℕ) (point : ℕ → V) : Finset V :=
  Finset.univ.image (fun i : Fin (n+1) => point i.val)

noncomputable def position (n : ℕ) (point : ℕ → V) (v : V) : ℕ :=
  (Function.invFun (fun i : Fin (n+1) => point i.val) v).val

theorem mem_imagePoints (n : ℕ) (point : ℕ → V) (v : V) :
    v ∈ imagePoints n point ↔ ∃ i ≤ n, point i = v := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i.val,by have := i.isLt; omega,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨i,by omega⟩,Finset.mem_univ _,rfl⟩

theorem position_of_point {n : ℕ} {point : ℕ → V} (h : IndexedPath adj n point)
    (i : ℕ) (hi : i ≤ n) : position n point (point i) = i := by
  have inj : Function.Injective (fun j : Fin (n+1) => point j.val) := by
    intro a b hab
    apply Fin.ext
    apply h.inj _ _ _ _ hab <;> have := a.isLt <;> have := b.isLt <;> omega
  have hh := Function.leftInverse_invFun inj (⟨i,by omega⟩ : Fin (n+1))
  exact congrArg Fin.val hh

theorem path_segment (K : Finset V) {n : ℕ} {point : ℕ → V} (h : IndexedPath adj n point)
    (hout : ∀ i, point i ∉ K) {p q : V}
    (hp : adj p (point 0)) (hq : adj (point n) q) :
    RankedSegment adj K (imagePoints n point) (position n point) (n+2) p q := by
  have him (i : ℕ) (hi : i ≤ n) : point i ∈ imagePoints n point :=
    (mem_imagePoints n point _).mpr ⟨i,hi,rfl⟩
  refine ⟨⟨point 0,him 0 (Nat.zero_le _)⟩,?_,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hvm
    obtain ⟨i,_,rfl⟩ := (mem_imagePoints n point _).mp hvm
    exact hout _ hv
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints n point _).mp hv
    rw [position_of_point adj h i hi]
    omega
  · intro a ha b hb heq
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints n point _).mp ha
    obtain ⟨j,hj,rfl⟩ := (mem_imagePoints n point _).mp hb
    rw [position_of_point adj h i hi,position_of_point adj h j hj] at heq
    exact congrArg point heq
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints n point _).mp hv
    rcases i with _|i
    · exact Or.inl hp
    · apply Or.inr
      refine ⟨point i,him i (by omega),h.adj i (by omega),?_⟩
      rw [position_of_point adj h i (by omega),position_of_point adj h (i+1) hi]
      omega
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints n point _).mp hv
    by_cases he : i=n
    · exact Or.inl (he ▸ hq)
    · apply Or.inr
      refine ⟨point (i+1),him (i+1) (by omega),h.adj i (by omega),?_⟩
      rw [position_of_point adj h i hi,position_of_point adj h (i+1) (by omega)]
      omega

structure STPartial (K : Finset V) (f : V → ℕ) (s t : V) : Prop where
  sm : s ∈ K
  tm : t ∈ K
  st : s ≠ t
  inj : ∀ a ∈ K, ∀ b ∈ K, f a = f b → a = b
  first : ∀ v ∈ K, v ≠ s → f s < f v
  last : ∀ v ∈ K, v ≠ t → f v < f t
  preceding : ∀ v ∈ K, v ≠ s → ∃ w ∈ K, adj w v ∧ f w < f v
  following : ∀ v ∈ K, v ≠ t → ∃ w ∈ K, adj v w ∧ f v < f w

/-- Each old rank is multiplied by k. All new ranks lie strictly between
the scaled ranks of the earlier attachment and the next old vertex. -/
theorem insert_ST_segment (K M : Finset V) (f g : V → ℕ) {k : ℕ}
    {s t p q : V} (o : STPartial adj K f s t)
    (seg : RankedSegment adj K M g k p q)
    (hp : p ∈ K) (hq : q ∈ K) (hpq : f p < f q) :
    ∃ f', STPartial adj (K ∪ M) f' s t := by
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
theorem ear_contacts (bc : Biconn (adj)) {K : Finset V}
    {s t : V} (hs : s ∈ K) (ht : t ∈ K) (hst : s ≠ t)
    (z : {v : V // v ∉ K}) :
    ∃ (p q : V) (x y : {v : V // v ∉ K}), p ∈ K ∧ q ∈ K ∧ p ≠ q ∧
        adj x p ∧ adj y q ∧ OutsideReach adj K z x ∧ OutsideReach adj K z y := by
  classical
  have one (r : V) (hr : r ∈ K) (w : V) (hw : w ∈ K) (hwr : w ≠ r) :
      ∃ (p : V) (x : {v : V // v ∉ K}), p ∈ K ∧ p ≠ r ∧
        adj x p ∧ OutsideReach adj K z x := by
    by_contra hn
    let P (v : V) : Prop := ∃ x : {v : V // v ∉ K}, x.val = v ∧ OutsideReach adj K z x
    have hz : z.val ≠ r := fun h => z.property (h.symm ▸ hr)
    have hstart : P z := ⟨z,rfl,Relation.ReflTransGen.refl⟩
    have hlast : P w := reach_closed (adj) (bc r z w hz hwr) hstart (by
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

include sym irr in
theorem grow (bc : Biconn (adj)) {s t : V} {K : Finset V} {f : V → ℕ}
    (o : STPartial adj K f s t) (hK : K ≠ Finset.univ) :
    ∃ L g, K ⊂ L ∧ STPartial adj L g s t := by
  classical
  have hk : ¬ (Finset.univ : Finset V) ⊆ K := by
    intro h
    exact hK (Finset.eq_univ_of_forall (fun v => h (Finset.mem_univ v)))
  obtain ⟨z,_,hz⟩ := Finset.not_subset.mp hk
  let z' : {v : V // v ∉ K} := ⟨z,hz⟩
  obtain ⟨p,q,x,y,hp,hq,hpq,hxp,hyq,hx,hy⟩ := ear_contacts adj bc o.sm o.tm o.st z'
  have hxy : OutsideReach adj K x y := (reach_symm adj sym K hx).trans hy
  have growth {v w : V} {a b : {v : V // v ∉ K}} (hv : v∈K) (hw : w∈K)
      (hlt : f v < f w)
      (hva : adj v a) (hbw : adj b w) (hab : OutsideReach adj K a b) :
      ∃ L g, K ⊂ L ∧ STPartial adj L g s t := by
    obtain ⟨n,P,hP,h0,hn,ho⟩ := indexed_outside_path adj sym irr K hab
    have h0' : adj v (P 0) := h0.symm ▸ hva
    have hn' : adj (P n) w := hn.symm ▸ hbw
    let M := imagePoints n P
    have seg : RankedSegment adj K M (position n P) (n+2) v w :=
      path_segment adj K hP ho h0' hn'
    obtain ⟨g,hg⟩ := insert_ST_segment adj K M f (position n P) o seg hv hw hlt
    refine ⟨K∪M,g,?_,hg⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left,fun h => ?_⟩
    obtain ⟨a,ha⟩ := seg.nonempty
    exact (Finset.disjoint_left.mp seg.disjoint (h ▸ Finset.mem_union_right K ha) ha)
  by_cases h : f p < f q
  · exact growth hp hq h (sym hxp) hyq hxy
  · have hn : f q < f p := by
      have hne : f p ≠ f q := fun hEq => hpq (o.inj p hp q hq hEq)
      omega
    exact growth hq hp hn (sym hyq) hxp (reach_symm adj sym K hxy)

include sym irr in
/-- Classical st-numbering with the terminal edge (st) prescribed:
    the initial edge is enlarged by ears, without requiring the graph
    to remain connected after deletion of both endpoints. -/
theorem exists_st_order (bc : Biconn (adj)) {s t : V} (st : adj s t) :
    ∃ f, STPartial adj Finset.univ f s t := by
  classical
  have ne : s ≠ t := fun h => irr s (h.symm ▸ st)
  let f₀ : V → ℕ := fun v => if v = s then 0 else 1
  let K₀ : Finset V := {s,t}
  have o₀ : STPartial adj K₀ f₀ s t := by
    constructor
    · simp [K₀]
    · simp [K₀]
    · exact ne
    · intro u hu v hv he
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all [f₀, ne.symm]
    · intro v hv hne
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact (hne rfl).elim
      · simp [f₀, ne.symm]
    · intro v hv hne
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · simp [f₀, ne.symm]
      · exact (hne rfl).elim
    · intro v hv hne
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact (hne rfl).elim
      · exact ⟨s,by simp [K₀],st,by simp [f₀,ne.symm]⟩
    · intro v hv hne
      simp only [K₀,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact ⟨t,by simp [K₀],st,by simp [f₀,ne.symm]⟩
      · exact (hne rfl).elim
  let F : Finset (Finset V) := Finset.univ.filter fun A => ∃ g, STPartial adj A g s t
  have hF : F.Nonempty := ⟨K₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f₀,o₀⟩⟩
  obtain ⟨K,hK,hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨f,o⟩ := (Finset.mem_filter.mp hK).2
  have hKall : K = Finset.univ := by
    by_contra hn
    obtain ⟨L,g,hKL,hg⟩ := grow adj sym irr bc o hn
    have hL : L ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg⟩
    exact (not_lt_of_ge (hmax L hL)) (Finset.card_lt_card hKL)
  exact ⟨f,hKall ▸ o⟩


end TIR3.GeneralST

#print axioms TIR3.GeneralST.exists_st_order
