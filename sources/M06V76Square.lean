import M06V77Anchor
import M06V76Cycles
import M06V74ShortCycle

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V76.Square

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

private theorem sum_four_intersections {A : Type*} [DecidableEq A]
    (w : A → ℝ) (a b c d : Finset A)
    (hac : Disjoint a c) (hbd : Disjoint b d) :
    (∑ v ∈ (a ∪ c) ∪ (b ∪ d), w v) +
      (∑ v ∈ a ∩ b, w v) + (∑ v ∈ a ∩ d, w v) +
      (∑ v ∈ c ∩ b, w v) + (∑ v ∈ c ∩ d, w v) =
      (∑ v ∈ a, w v) + (∑ v ∈ b, w v) +
      (∑ v ∈ c, w v) + (∑ v ∈ d, w v) := by
  have hh : (a ∪ c) ∩ (b ∪ d) = ((a ∩ b) ∪ (a ∩ d)) ∪ ((c ∩ b) ∪ (c ∩ d)) := by
    ext x; simp only [Finset.mem_inter,Finset.mem_union]; tauto
  have hd₁ : Disjoint (a ∩ b) (a ∩ d) :=
    hbd.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd₂ : Disjoint (c ∩ b) (c ∩ d) :=
    hbd.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd₃ : Disjoint ((a ∩ b) ∪ (a ∩ d)) ((c ∩ b) ∪ (c ∩ d)) :=
    hac.mono (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have he : (∑ v ∈ (a ∪ c) ∪ (b ∪ d), w v) + (∑ v ∈ (a ∪ c) ∩ (b ∪ d), w v) = (∑ v ∈ a ∪ c, w v) + (∑ v ∈ b ∪ d, w v) := Finset.sum_union_inter
  rw [hh,Finset.sum_union hd₃, Finset.sum_union hd₁, Finset.sum_union hd₂,
    Finset.sum_union hac,Finset.sum_union hbd] at he
  linarith

omit [Fintype V] [DecidableEq E] in
private theorem disjoint_inside {S T : Finset V} (h : Disjoint S T) :
    Disjoint (inside G S) (inside G T) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have hn : (G.ends e).Nonempty := Finset.card_pos.mp (by rw [G.loopless]; decide)
  obtain ⟨x,hx⟩ := hn
  exact Finset.disjoint_left.mp h ((mem_inside_iff_endpoints G).mp he hx)
    ((mem_inside_iff_endpoints G).mp hf hx)

omit [Fintype V] in
/-- Actual graph inequality: the four neighbouring overlap prices are deducted from the
four saturated support prices. Edges not in those four supports can only lower the union price. -/
theorem four_support_cost (r : V → ℝ) (A B C D : Finset V)
    (hac : Disjoint A C) (hbd : Disjoint B D) :
    cost G r (((A ∪ C) ∪ (B ∪ D))) +
      cost G r (A ∩ B) + cost G r (A ∩ D) +
      cost G r (C ∩ B) + cost G r (C ∩ D) ≤
      cost G r A + cost G r B + cost G r C + cost G r D := by
  have hR := sum_four_intersections r A B C D hac hbd
  have hV := sum_four_intersections (fun _ : V => (1 : ℝ)) A B C D hac hbd
  have hE := sum_four_intersections (fun _ : E => (1 : ℝ))
    (inside G A) (inside G B) (inside G C) (inside G D)
    (disjoint_inside G hac) (disjoint_inside G hbd)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hV hE
  simp only [← M06.V73.inside_inter G] at hE
  have hem : ((inside G A ∪ inside G C) ∪ (inside G B ∪ inside G D)).card ≤
      (inside G ((A ∪ C) ∪ (B ∪ D))).card :=
    Finset.card_le_card (Finset.union_subset
      (Finset.union_subset
        (internal_mono G (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))
        (internal_mono G (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)))
      (Finset.union_subset
        (internal_mono G (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))
        (internal_mono G (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right))))
  have hem' : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hem
  simp only [M06.V73.cost_count]
  linarith


theorem pair_cost_lower (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (A B : Finset V) (ha : M06.V77.saturated G r A) (hb : M06.V77.saturated G r B)
    (H : ∃ v ∈ A ∩ B, M06.V77.deg G (A ∩ B) v = 1) :
    4 + 6 * (∑ v ∈ A ∩ B, r v) ≤ cost G r (A ∩ B) := by
  obtain ⟨v,hv,hd⟩ := H
  have hu := M06.V77.union_eligible G A B ha.1 hb.1 ⟨v,hv⟩
  have hp := (M06.V73.pair_intersection G r hr budget A B v hv hd ha.2.2 hb.2.2
    (budget _ hu)).1
  rw [M06.V73.cost_count]
  rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> norm_num <;> linarith

/-- Four saturating overlaps are impossible when they cover a square of mass two and
one additional positive vertex. Adjacent intersections are checked directly in the
cubic graph by the common-leaf lemma, not by an assumed local price. -/
theorem square_four_overlaps (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (budget : ∀ S, eligible G S → 6 ≤ cost G r S)
    (Q A B C D : Finset V) (x : V)
    (ha : M06.V77.saturated G r A) (hb : M06.V77.saturated G r B)
    (hc : M06.V77.saturated G r C) (hd : M06.V77.saturated G r D)
    (hAC : Disjoint A C) (hBD : Disjoint B D)
    (hAB : ∃ v ∈ A ∩ B, M06.V77.deg G (A ∩ B) v = 1)
    (hAD : ∃ v ∈ A ∩ D, M06.V77.deg G (A ∩ D) v = 1)
    (hCB : ∃ v ∈ C ∩ B, M06.V77.deg G (C ∩ B) v = 1)
    (hCD : ∃ v ∈ C ∩ D, M06.V77.deg G (C ∩ D) v = 1)
    (hQ : Q ⊆ (A ∪ C) ∩ (B ∪ D)) (hx : x ∈ (A ∪ C) ∩ (B ∪ D))
    (hnx : x ∉ Q) (hMass : 6 * (∑ v ∈ Q, r v) = 2) : False := by
  have hU₁ := M06.V77.union_eligible G A B ha.1 hb.1 (hAB.imp fun _ h => h.1)
  have hU₂ := M06.V77.union_eligible G (A ∪ B) C hU₁ hc.1 (by
    obtain ⟨v,hv,_⟩ := hCB
    exact ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hv).2),
      (Finset.mem_inter.mp hv).1⟩⟩)
  have hU₃ := M06.V77.union_eligible G ((A ∪ B) ∪ C) D hU₂ hd.1 (by
    obtain ⟨v,hv,_⟩ := hCD
    exact ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hv).1),
      (Finset.mem_inter.mp hv).2⟩⟩)
  have hUeq : ((A ∪ B) ∪ C) ∪ D = (A ∪ C) ∪ (B ∪ D) := by
    ext v; simp only [Finset.mem_union]; tauto
  rw [hUeq] at hU₃
  have hU := budget _ hU₃
  have hall := four_support_cost G r A B C D hAC hBD
  rw [ha.2.2,hb.2.2,hc.2.2,hd.2.2] at hall
  have hI : (∑ v ∈ (A ∪ C) ∩ (B ∪ D), r v) =
      (∑ v ∈ A ∩ B, r v) + (∑ v ∈ A ∩ D, r v) +
      (∑ v ∈ C ∩ B, r v) + (∑ v ∈ C ∩ D, r v) := by
    have h₁ := sum_four_intersections r A B C D hAC hBD
    have h₂ : (∑ v ∈ (A ∪ C) ∪ (B ∪ D), r v) +
        (∑ v ∈ (A ∪ C) ∩ (B ∪ D), r v) =
        (∑ v ∈ A ∪ C, r v) + (∑ v ∈ B ∪ D, r v) := Finset.sum_union_inter
    rw [Finset.sum_union hAC, Finset.sum_union hBD] at h₂
    linarith
  have hS : insert x Q ⊆ (A ∪ C) ∩ (B ∪ D) := Finset.insert_subset hx hQ
  have hW := Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => (hr i).le)
  rw [Finset.sum_insert hnx] at hW
  linarith [pair_cost_lower G r hr budget A B ha hb hAB,
    pair_cost_lower G r hr budget A D ha hd hAD,
    pair_cost_lower G r hr budget C B hc hb hCB,
    pair_cost_lower G r hr budget C D hc hd hCD, hr x]

#print axioms M06.V76.Square.four_support_cost
#print axioms M06.V76.Square.pair_cost_lower
#print axioms M06.V76.Square.square_four_overlaps


omit [Fintype V] in
/-- In a cubic graph a vertex of internal degree at least two that misses one of its
ports uses both other ports. -/
theorem minimum_degree_fills_ports (S : Finset V) (q : V)
    (hdeg : 2 ≤ M06.V77.deg G S q) {e f : E}
    (he : q ∈ G.ends e) (hf : q ∈ G.ends f) (hn : f ∉ inside G S) (hne : e ≠ f) :
    e ∈ inside G S := by
  let L := inside G S ∩ ports G q
  have hh : L ⊆ (ports G q).erase f := by
    intro g hg
    obtain ⟨hg1,hg2⟩ := Finset.mem_inter.mp hg
    exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hg1),hg2⟩
  have hc : ((ports G q).erase f).card = 2 := by
    have hp : (ports G q).card = 3 := G.cubic q
    rw [Finset.card_erase_of_mem ((mem_ports G q f).mpr hf), hp]
  have hel := Finset.eq_of_subset_of_card_le hh (by
    rw [hc]; exact hdeg)
  have heL : e ∈ L := hel ▸ Finset.mem_erase.mpr ⟨hne,(mem_ports G q e).mpr he⟩
  exact (Finset.mem_inter.mp heL).1

omit [Fintype V] in
omit [DecidableEq E] in
theorem singleton_no_edges (v : V) : inside G {v} = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro e he
  have h := Finset.card_le_card ((mem_inside_iff_endpoints G).mp he)
  rw [G.loopless,Finset.card_singleton] at h
  omega

/-- Two eligible supports cannot intersect in just one vertex: their two ports at
that vertex have a common edge in a cubic network. -/
theorem nonempty_inter_card_two (A B : Finset V)
    (ha : eligible G A) (hb : eligible G B) (h : (A ∩ B).Nonempty) :
    2 ≤ (A ∩ B).card := by
  obtain ⟨q,hq⟩ := h
  by_contra! hsmall
  have hz : (A ∩ B).card = 1 := by
    have := Finset.card_pos.mpr (show (A ∩ B).Nonempty from ⟨q,hq⟩)
    omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hz
  let L := inside G A ∩ ports G q
  let R := inside G B ∩ ports G q
  have hL : 2 ≤ L.card := ha.2.2 q (Finset.mem_inter.mp hq).1
  have hR : 2 ≤ R.card := hb.2.2 q (Finset.mem_inter.mp hq).2
  have hU : (L ∪ R).card ≤ 3 := by
    rw [← G.cubic q]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hI : (L ∩ R).card = 0 := by
    have hs : L ∩ R ⊆ inside G (A ∩ B) := by
      intro e he
      simp only [L,R,Finset.mem_inter] at he
      rw [M06.V77.inter_inside]
      exact Finset.mem_inter.mpr ⟨he.1.1,he.2.1⟩
    rw [hv,singleton_no_edges G] at hs
    exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp hs)
  have := Finset.card_union_add_card_inter L R
  omega

/-- If Q has degree two at q and meets S there only, the intersection of other
supports inside S has at most one port at q. An exhibited spoke gives equality. -/
theorem shared_spoke_leaf (Q S : Finset V) (q : V)
    (hQ : M06.V77.deg G Q q = 2) (hI : Q ∩ S = {q})
    (e : E) (he : e ∈ inside G S) (hq : q ∈ G.ends e) :
    M06.V77.deg G S q = 1 := by
  let L := inside G S ∩ ports G q
  let R := inside G Q ∩ ports G q
  have heL : e ∈ L := Finset.mem_inter.mpr ⟨he,(mem_ports G q e).mpr hq⟩
  have hpos : 0 < L.card := Finset.card_pos.mpr ⟨e,heL⟩
  have hR : R.card = 2 := hQ
  have hU : (L ∪ R).card ≤ 3 := by
    rw [← G.cubic q]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hnone : (L ∩ R).card = 0 := by
    have hsub : L ∩ R ⊆ inside G (Q ∩ S) := by
      intro a ha
      simp only [L,R,Finset.mem_inter] at ha
      rw [M06.V77.inter_inside]
      exact Finset.mem_inter.mpr ⟨ha.2.1,ha.1.1⟩
    rw [hI,singleton_no_edges G] at hsub
    exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
  have := Finset.card_union_add_card_inter L R
  change L.card = 1
  omega

omit [Fintype V] in
/-- The gap behind the v76 'exclusive edge' rule, now stated for actual edges. -/
theorem exclusive_edge_mem_cross (S T : Finset V) (u v : V)
    (hu : u ∈ S) (hu' : u ∉ T) (hv : v ∈ T) (hv' : v ∉ S)
    (e : E) (he : u ∈ G.ends e) (hf : v ∈ G.ends e) :
    e ∈ M06.V73.cross G S T := by
  have hEnds : ({u,v} : Finset V) = G.ends e := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨he,Finset.singleton_subset_iff.mpr hf⟩
    · have hne : u ≠ v := fun h => hv' (h ▸ hu)
      rw [Finset.card_pair hne,G.loopless]
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_inside_iff_endpoints G).mpr
    rw [← hEnds]
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union.mpr (Or.inl hu),
      Finset.singleton_subset_iff.mpr (Finset.mem_union.mpr (Or.inr hv))⟩
  · intro hn
    rcases Finset.mem_union.mp hn with hn|hn
    · exact hv' ((mem_inside_iff_endpoints G).mp hn hf)
    · exact hu' ((mem_inside_iff_endpoints G).mp hn he)

#print axioms M06.V76.Square.minimum_degree_fills_ports
#print axioms M06.V76.Square.singleton_no_edges
#print axioms M06.V76.Square.nonempty_inter_card_two
#print axioms M06.V76.Square.shared_spoke_leaf
#print axioms M06.V76.Square.exclusive_edge_mem_cross

theorem side_support_cycle (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (budget : ∀ S, eligible G S → 6 ≤ cost G r S)
    (noTriangle : ¬ ∃ U : Finset V, U.card = 3 ∧ (inside G U).card = 3)
    {Q R : Finset V} (hQ : M06.V77.saturated G r Q) (hR : M06.V77.saturated G r R)
    (hc : M06.V74.Cycle G Q) (hI : (Q ∩ R).card = 2)
    (hLeaf : ∃ q ∈ Q ∩ R, M06.V77.deg G (Q ∩ R) q = 1) :
    M06.V74.Cycle G R ∧ R.card ≤ 5 ∧ M06.V73.cross G Q R = ∅ := by
  obtain ⟨q,hq,hl⟩ := hLeaf
  have he := M06.V77.union_eligible G Q R hQ.1 hR.1 ⟨q,hq⟩
  have ⟨hstat,hcross⟩ := M06.V73.pair_intersection G r hr budget Q R q hq hl
    hQ.2.2 hR.2.2 (budget _ he)
  have heq : (inside G (Q ∩ R)).card + 1 = (Q ∩ R).card := by
    rcases hstat with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega
  have hn : (R \ (Q ∩ R)).Nonempty := Finset.sdiff_nonempty.mpr (by
    intro hs
    have hc := Finset.Subset.antisymm hs (Finset.inter_subset_right : Q ∩ R ⊆ R)
    rw [← hc] at hl
    change subdegree G (inside G R) q = 1 at hl
    have hh := hR.1.2.2 q (Finset.mem_inter.mp hq).2
    exact (by omega : False))
  have port (v : V) (hv : v ∈ Q ∩ R) :
      subdegree G (inside G R) v ≤ subdegree G (inside G (Q ∩ R)) v + 1 := by
    have h := M06.V74.port_count_inter G Q R v
    rw [hc _ (Finset.mem_inter.mp hv).1] at h
    omega
  have hRat : M06.V74.Saturated G r R := ⟨hR.2.1,hR.1,hR.2.2⟩
  obtain ⟨hlo,hhi,hiff⟩ := M06.V74.crossing_classification G hr budget hRat
    Finset.inter_subset_right heq ⟨q,hq⟩ (by omega) hn port
  have hcyc := hiff.mpr (by omega)
  have hshort := M06.V74.cycle_short_of_saturated G hr hRat hcyc noTriangle
  exact ⟨hcyc,by omega,hcross⟩

theorem square_weight (r : V → ℝ) (Q : Finset V) (hQ : M06.V77.saturated G r Q)
    (hc : M06.V74.Cycle G Q) (hsize : Q.card = 4) :
    6 * (∑ v ∈ Q, r v) = 2 := by
  have he := (M06.V74.cycle_iff_edgecount G hQ.1).mp hc
  have hw := M06.V73.cost_count G r Q
  rw [hQ.2.2,he,hsize] at hw
  norm_num at hw
  linarith

/-- A pair of eligible supports whose first member has at most five vertices and
four vertices not in its partner must be disjoint; no possible common degree-two vertex. -/
theorem short_opposite_disjoint (A B X : Finset V)
    (ha : eligible G A) (hb : eligible G B) (hsize : A.card ≤ 5)
    (hX : X ⊆ A \ B) (hcard : 4 ≤ X.card) : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro v hvA hvB
  have hh := nonempty_inter_card_two G A B ha hb ⟨v,Finset.mem_inter.mpr ⟨hvA,hvB⟩⟩
  have hle := Finset.card_le_card hX
  have hunion : (A \ B) ∪ (A ∩ B) = A := by
    ext x; simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]; tauto
  have hdis : Disjoint (A \ B) (A ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hz := Finset.card_union_of_disjoint hdis
  rw [hunion] at hz
  omega

#print axioms M06.V76.Square.side_support_cycle
#print axioms M06.V76.Square.square_weight
#print axioms M06.V76.Square.short_opposite_disjoint

set_option maxHeartbeats 1500000 in
/-- The v76 four side supports are impossible already in the graph model.
The equation for the exclusive/unidentified additional vertices is replaced with
the four-way submodular identity; the only support input is the side profile. -/
theorem square_side_obstruction (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (budget : ∀ S, eligible G S → 6 ≤ cost G r S)
    (noTriangle : ¬ ∃ U : Finset V, U.card = 3 ∧ (inside G U).card = 3)
    (Q : Finset V) (q x : Fin 4 → V) (s e : Fin 4 → E) (R : Fin 4 → Finset V)
    (hq : Function.Injective q) (hQ' : Q = Finset.univ.image q)
    (hQ : M06.V77.saturated G r Q) (hC : M06.V74.Cycle G Q)
    (hx : ∀ i, x i ∉ Q)
    (hEs : ∀ i, G.ends (s i) = {q i, q (i+1)})
    (hEe : ∀ i, G.ends (e i) = {q i, x i})
    (hR : ∀ i, M06.V77.saturated G r (R i))
    (hI : ∀ i, Q ∩ R i = {q i,q (i+1)}) : False := by
  have qQ (i : Fin 4) : q i ∈ Q := by rw [hQ']; exact Finset.mem_image_of_mem q (Finset.mem_univ _)
  have qR (i j : Fin 4) : q j ∈ R i ↔ j=i ∨ j=i+1 := by
    have hh : q j ∈ R i ↔ q j ∈ Q ∩ R i := by simp [qQ j]
    rw [hh,hI i]; simp only [Finset.mem_insert, Finset.mem_singleton,hq.eq_iff]
  have noSelf : ∀ i : Fin 4, i ≠ i+1 := by decide
  have qse (i : Fin 4) : q i ∈ G.ends (s i) := by rw [hEs]; simp
  have qse' (i : Fin 4) : q (i+1) ∈ G.ends (s i) := by rw [hEs]; simp
  have qe (i : Fin 4) : q i ∈ G.ends (e i) := by rw [hEe]; simp
  have xe (i : Fin 4) : x i ∈ G.ends (e i) := by rw [hEe]; simp
  have Ginside (i : Fin 4) : s i ∈ inside G Q :=
    (mem_inside_iff_endpoints G).mpr (by rw [hEs]; exact Finset.insert_subset_iff.mpr ⟨qQ _,Finset.singleton_subset_iff.mpr (qQ _)⟩)
  have sideCard (i : Fin 4) : (Q ∩ R i).card = 2 := by rw [hI,Finset.card_pair (fun hh => noSelf i (hq hh))]
  have sideLeaf (i : Fin 4) : M06.V77.deg G (Q ∩ R i) (q i) = 1 := by
    let L := inside G (Q ∩ R i) ∩ ports G (q i)
    have hne : q i ≠ q (i+1) := fun h => noSelf i (hq h)
    have hl : s i ∈ L := by
      refine Finset.mem_inter.mpr ⟨(mem_inside_iff_endpoints G).mpr ?_, (mem_ports G _ _).mpr (qse i)⟩
      rw [hEs,hI]
    have hlow : 0 < L.card := Finset.card_pos.mpr ⟨s i,hl⟩
    have hs : L ⊆ ports G (q i) ∩ ports G (q (i+1)) := by
      intro a ha
      obtain ⟨ha,hp⟩ := Finset.mem_inter.mp ha
      have hh := (mem_inside_iff_endpoints G).mp ha
      rw [hI i] at hh
      have heq : G.ends a = ({q i,q (i+1)} : Finset V) :=
        Finset.eq_of_subset_of_card_le hh (by rw [G.loopless,Finset.card_pair hne])
      exact Finset.mem_inter.mpr ⟨hp,(mem_ports G _ _).mpr (by rw [heq]; simp)⟩
    have hh := (Finset.card_le_card hs).trans (cubicPorts_simple G hne)
    change L.card = 1
    omega
  have sideData (i : Fin 4) : M06.V74.Cycle G (R i) ∧ (R i).card ≤ 5 ∧
      M06.V73.cross G Q (R i) = ∅ :=
    side_support_cycle G r hr budget noTriangle hQ (hR i) hC (sideCard i)
      ⟨q i,Finset.mem_inter.mpr ⟨qQ i,(qR i i).mpr (Or.inl rfl)⟩,sideLeaf i⟩
  have hneighbor : ∀ i j : Fin 4, j=i ∨ j=i+1 →
      ∃ k : Fin 4, (j=k ∧ k+1≠i ∧ k+1≠i+1) ∨ (j=k+1 ∧ k≠i ∧ k≠i+1) := by decide
  have spokeIn {i j : Fin 4} (hj : q j ∈ R i) : e j ∈ inside G (R i) := by
    obtain ⟨k,hk⟩ := hneighbor i j ((qR i j).mp hj)
    have hm : 2 ≤ M06.V77.deg G (R i) (q j) := (hR i).1.2.2 _ hj
    have hne : e j ≠ s k := by
      intro h
      exact hx j ((mem_inside_iff_endpoints G).mp (Ginside k) (h ▸ xe j))
    rcases hk with ⟨hk,hni,hnj⟩ | ⟨hk,hni,hnj⟩
    · have hnot : s k ∉ inside G (R i) := fun h =>
        ((qR i (k+1)).not.mpr (not_or.mpr ⟨hni,hnj⟩))
          ((mem_inside_iff_endpoints G).mp h (qse' k))
      exact minimum_degree_fills_ports G _ _ hm (qe j) (hk.symm ▸ qse k) hnot hne
    · have hnot : s k ∉ inside G (R i) := fun h =>
        ((qR i k).not.mpr (not_or.mpr ⟨hni,hnj⟩))
          ((mem_inside_iff_endpoints G).mp h (qse k))
      exact minimum_degree_fills_ports G _ _ hm (qe j) (hk.symm ▸ qse' k) hnot hne
  have xR (i j : Fin 4) : x j ∈ R i ↔ q j ∈ R i := by
    constructor
    · intro h
      by_contra hr'
      have hbad := exclusive_edge_mem_cross G Q (R i) (q j) (x j) (qQ _) hr' h (hx _) _ (qe _) (xe _)
      rw [(sideData i).2.2] at hbad
      simp at hbad
    · intro h
      exact (mem_inside_iff_endpoints G).mp (spokeIn h) (xe _)
  have distinctCases : ∀ i j : Fin 4, i ≠ j →
      ∃ k : Fin 4, (i=k ∨ i=k+1) ∧ j≠k ∧ j≠k+1 := by decide
  have xInjective : Function.Injective x := by
    intro i j hh
    by_cases hEq : i = j
    · exact hEq
    exfalso
    obtain ⟨k,hi,hj₁,hj₂⟩ := distinctCases i j hEq
    have hm := (xR k i).mpr ((qR k i).mpr hi)
    rw [hh,xR,qR] at hm
    exact hm.elim hj₁ hj₂
  have oppCases : ∀ i : Fin 4,
      (i ≠ i+2 ∧ i ≠ (i+2)+1) ∧ (i+1 ≠ i+2 ∧ i+1 ≠ (i+2)+1) := by decide
  have opp (i : Fin 4) : Disjoint (R i) (R (i+2)) := by
    let X : Finset V := {q i,q (i+1),x i,x (i+1)}
    have hh : X ⊆ R i \ R (i+2) := by
      intro v hv
      have h0 := qR i i
      have h1 := qR i (i+1)
      have h2 := qR (i+2) i
      have h3 := qR (i+2) (i+1)
      have hx0 := xR i i
      have hx1 := xR i (i+1)
      have hx2 := xR (i+2) i
      have hx3 := xR (i+2) (i+1)
      obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := oppCases i
      simp only [X,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with eq|eq|eq|eq
      · rw [eq]; exact Finset.mem_sdiff.mpr ⟨h0.mpr (Or.inl rfl),h2.not.mpr (not_or.mpr ⟨h₁,h₂⟩)⟩
      · rw [eq]; exact Finset.mem_sdiff.mpr ⟨h1.mpr (Or.inr rfl),h3.not.mpr (not_or.mpr ⟨h₃,h₄⟩)⟩
      · rw [eq]; exact Finset.mem_sdiff.mpr ⟨hx0.mpr (h0.mpr (Or.inl rfl)),hx2.not.mpr (h2.not.mpr (not_or.mpr ⟨h₁,h₂⟩))⟩
      · rw [eq]; exact Finset.mem_sdiff.mpr ⟨hx1.mpr (h1.mpr (Or.inr rfl)),hx3.not.mpr (h3.not.mpr (not_or.mpr ⟨h₃,h₄⟩))⟩
    have hn0 : q i ≠ q (i+1) := fun h => noSelf i (hq h)
    have hn1 : x i ≠ x (i+1) := fun h => noSelf i (xInjective h)
    have hn2 (j k : Fin 4) : q j ≠ x k := fun h => hx k (h ▸ qQ j)
    have hcard : X.card = 4 := by
      simp [X, Finset.card_insert_of_not_mem,hn0,hn1,hn2]
    exact short_opposite_disjoint G (R i) (R (i+2)) X
      (hR i).1 (hR (i+2)).1 (sideData i).2.1 hh hcard.ge
  have near (i j k : Fin 4) (hij : ∀ v : Fin 4,
      (v=i ∨ v=i+1) ∧ (v=j ∨ v=j+1) ↔ v=k) :
      ∃ v ∈ R i ∩ R j, M06.V77.deg G (R i ∩ R j) v = 1 := by
    have both := (hij k).mpr rfl
    have hm : q k ∈ R i ∩ R j := Finset.mem_inter.mpr ⟨(qR i k).mpr both.1,(qR j k).mpr both.2⟩
    have hI : Q ∩ (R i ∩ R j) = {q k} := by
      ext v
      constructor
      · intro hv
        obtain ⟨hv,hm'⟩ := Finset.mem_inter.mp hv
        rw [hQ'] at hv
        obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hv
        have h := (hij l).mp ⟨(qR i l).mp (Finset.mem_inter.mp hm').1,
          (qR j l).mp (Finset.mem_inter.mp hm').2⟩
        simp [h]
      · intro hv
        have hh := Finset.mem_singleton.mp hv
        exact hh.symm ▸ Finset.mem_inter.mpr ⟨qQ k,hm⟩
    have he : e k ∈ inside G (R i ∩ R j) := by
      rw [M06.V77.inter_inside]
      exact Finset.mem_inter.mpr ⟨spokeIn (Finset.mem_inter.mp hm).1,spokeIn (Finset.mem_inter.mp hm).2⟩
    exact ⟨q k,hm,shared_spoke_leaf G Q _ _ (hC _ (qQ k)) hI _ he (qe k)⟩
  have bothQ : ∀ j : Fin 4, (j=0 ∨ j=0+1 ∨ j=2 ∨ j=2+1) ∧
      (j=1 ∨ j=1+1 ∨ j=3 ∨ j=3+1) := by decide
  have cov : Q ⊆ (R 0 ∪ R 2) ∩ (R 1 ∪ R 3) := by
    intro v hv
    rw [hQ'] at hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    simp only [Finset.mem_inter,Finset.mem_union,qR]
    rcases bothQ j with ⟨h1,h2⟩
    tauto
  have xx : x 0 ∈ (R 0 ∪ R 2) ∩ (R 1 ∪ R 3) := by
    simp only [Finset.mem_inter,Finset.mem_union,xR,qR]
    decide
  have Qcard : Q.card = 4 := by rw [hQ',Finset.card_image_of_injective _ hq,Finset.card_univ]; decide
  exact square_four_overlaps G r hr budget Q (R 0) (R 1) (R 2) (R 3) (x 0)
    (hR 0) (hR 1) (hR 2) (hR 3) (opp 0) (opp 1)
    (near 0 1 1 (by decide)) (near 0 3 0 (by decide))
    (near 2 1 2 (by decide)) (near 2 3 3 (by decide))
    cov xx (hx 0) (square_weight G r Q hQ hC Qcard)

#print axioms M06.V76.Square.square_side_obstruction
end M06.V76.Square
