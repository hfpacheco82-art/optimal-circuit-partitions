import M07V80OrderPath

open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

theorem nonterminal_neighbor {u t : V} {e : E} (he : G.ends e = {u,t}) :
    ∃ a : {v : V // v ∉ ({u,t} : Finset V)}, Adjacent G u a := by
  have hue : e ∈ ports G u := (mem_ports G u e).mpr (by simp [he])
  have hcard : ((ports G u).erase e).card = 2 := by
    rw [Finset.card_erase_of_mem hue]
    exact congrArg (· - 1) (G.cubic u)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < ((ports G u).erase e).card)
  have huj := (mem_ports G u j).mp (Finset.mem_erase.mp hj).2
  have hrest := Finset.card_erase_of_mem huj
  rw [G.loopless] at hrest
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < ((G.ends j).erase u).card)
  have hau := (Finset.mem_erase.mp ha).1
  have haj := (Finset.mem_erase.mp ha).2
  have hjEq : G.ends j = {u,a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨huj,Finset.singleton_subset_iff.mpr haj⟩
    · simp [G.loopless,hau.symm]
  have hat : a ≠ t := by
    intro h
    exact (Finset.mem_erase.mp hj).1 (G.simple (by simpa [h,he] using hjEq))
  exact ⟨⟨a,by simp [hau,hat]⟩,hau.symm,j,hjEq⟩

/-- A simple path with two designated final positions generates the initial
partial order, whose witnesses use the neighboring path vertices. -/
theorem partial_from_path {n : ℕ} {point : ℕ → V} (h : IndexedPath G (n+2) point) :
    PartialOrderData G (imagePoints (n+2) point) (position (n+2) point)
      (point 0) (point (n+1)) (point (n+2)) := by
  have im (i : ℕ) (hi : i ≤ n+2) : point i ∈ imagePoints (n+2) point :=
    (mem_imagePoints (n+2) point _).mpr ⟨i,hi,rfl⟩
  have pos (i : ℕ) (hi : i ≤ n+2) := position_of_point G h i hi
  have get {i j : ℕ} (hi : i ≤ n+2) (hj : j ≤ n+2) (hne : i ≠ j) : point i ≠ point j :=
    fun hEq => hne (h.inj i hi j hj hEq)
  refine ⟨im 0 (by omega),im (n+1) (by omega),im (n+2) (by omega),
    get (by omega) (by omega) (by omega),
    get (by omega) (by omega) (by omega),
    get (by omega) (by omega) (by omega),?_,?_,?_,?_,?_,?_⟩
  · intro a ha b hb heq
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints (n+2) point a).mp ha
    obtain ⟨j,hj,rfl⟩ := (mem_imagePoints (n+2) point b).mp hb
    rw [pos i hi,pos j hj] at heq
    exact congrArg point heq
  · intro v hv hne
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints (n+2) point v).mp hv
    rw [pos 0 (by omega),pos i hi]
    have hi0 : i ≠ 0 := fun h => hne (congrArg point h)
    omega
  · intro v hv hne
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints (n+2) point v).mp hv
    rw [pos (n+2) (by omega),pos i hi]
    have hiN : i ≠ n+2 := fun h => hne (congrArg point h)
    omega
  · intro v hv hnt hnu
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints (n+2) point v).mp hv
    rw [pos (n+1) (by omega),pos i hi]
    have hiT : i ≠ n+2 := fun h => hnt (congrArg point h)
    have hiU : i ≠ n+1 := fun h => hnu (congrArg point h)
    omega
  · intro v hv hne
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints (n+2) point v).mp hv
    have hi0 : i ≠ 0 := fun h => hne (congrArg point h)
    have hiP : i-1+1=i := by omega
    refine ⟨point (i-1), im (i-1) (by omega),?_,?_⟩
    · have hp := h.adj (i-1) (by omega)
      rwa [hiP] at hp
    · rw [pos (i-1) (by omega),pos i hi]
      omega
  · intro v hv hne
    obtain ⟨i,hi,rfl⟩ := (mem_imagePoints (n+2) point v).mp hv
    have hiN : i ≠ n+2 := fun h => hne (congrArg point h)
    refine ⟨point (i+1), im (i+1) (by omega),h.adj i (by omega),?_⟩
    rw [pos (i+1) (by omega),pos i hi]
    omega

theorem initial_partial_order (h3 : Cut3 G) {u t : V} (hut : u ≠ t)
    {e : E} (he : G.ends e = {u,t}) :
    ∃ (s : V) (K : Finset V) (f : V → ℕ), PartialOrderData G K f s u t := by
  obtain ⟨a,ha⟩ := nonterminal_neighbor G he
  obtain ⟨b,hb⟩ := nonterminal_neighbor G (show G.ends e = {t,u} by rwa [Finset.pair_comm])
  let s : {v : V // v ∉ ({u,t} : Finset V)} := ⟨b,by
    intro h
    exact b.property (by simpa only [Finset.mem_insert,Finset.mem_singleton,or_comm] using h)⟩
  obtain ⟨n,P,hP,h0,hn,ho⟩ := indexed_outside_path G {u,t}
    (terminal_outside_preconnected G h3 hut he s a)
  let Q (i : ℕ) := if i ≤ n then P i else if i = n+1 then u else t
  have old {i : ℕ} (h : i ≤ n) : Q i = P i := if_pos h
  have next : Q (n+1) = u := by simp [Q]
  have finish : Q (n+2) = t := by
    have h : n+2 ≠ n+1 := by omega
    simp [Q,h]
  have outsideU (i : ℕ) : P i ≠ u := fun h => ho i (by simp [h])
  have outsideT (i : ℕ) : P i ≠ t := fun h => ho i (by simp [h])
  have hQ : IndexedPath G (n+2) Q := by
    constructor
    · intro i hi j hj hij
      rcases le_or_gt i n with hI|hI <;> rcases le_or_gt j n with hJ|hJ
      · rw [old hI,old hJ] at hij
        exact hP.inj i hI j hJ hij
      · rw [old hI] at hij
        have h : j=n+1 ∨ j=n+2 := by omega
        rcases h with rfl|rfl
        · exact ((outsideU i) (hij.trans next)).elim
        · exact ((outsideT i) (hij.trans finish)).elim
      · rw [old hJ] at hij
        have h : i=n+1 ∨ i=n+2 := by omega
        rcases h with rfl|rfl
        · exact ((outsideU j) (hij.symm.trans next)).elim
        · exact ((outsideT j) (hij.symm.trans finish)).elim
      · have h : i=n+1 ∨ i=n+2 := by omega
        have h' : j=n+1 ∨ j=n+2 := by omega
        rcases h with rfl|rfl <;> rcases h' with rfl|rfl
        · rfl
        · exact (hut (next.symm.trans (hij.trans finish))).elim
        · exact (hut (next.symm.trans (hij.symm.trans finish))).elim
        · rfl
    · intro i hi
      by_cases hl : i<n
      · rw [old (by omega : i ≤ n),old (by omega : i+1 ≤ n)]
        exact hP.adj i hl
      · have idx : i=n ∨ i=n+1 := by omega
        rcases idx with idx|idx
        · subst i
          rw [old (by omega : n ≤ n),hn,next]
          exact adjacent_symm G ha
        · subst i
          rw [next,show n+1+1=n+2 by omega,finish]
          exact ⟨hut,e,he⟩
  refine ⟨s.val,imagePoints (n+2) Q,position (n+2) Q,?_⟩
  have hh := partial_from_path G hQ
  rw [old (Nat.zero_le n),h0,next,finish] at hh
  exact hh

theorem partial_can_grow (h3 : Cut3 G) {u t : V} {e : E} (he : G.ends e = {u,t})
    {s : V} {K : Finset V} {f : V → ℕ} (o : PartialOrderData G K f s u t)
    (hK : K ≠ Finset.univ) :
    ∃ L g, K ⊂ L ∧ PartialOrderData G L g s u t := by
  classical
  have hk : ¬ (Finset.univ : Finset V) ⊆ K := by
    intro h
    exact hK (Finset.eq_univ_of_forall (fun v => h (Finset.mem_univ v)))
  obtain ⟨z,_,hz⟩ := Finset.not_subset.mp hk
  let z' : {v : V // v ∉ K} := ⟨z,hz⟩
  obtain ⟨p,q,x,y,hp,hq,hpq,hpu,hpt,hxp,hyq,hx,hy⟩ :=
    ear_contacts_of_proper G h3 K o.sm o.um o.tm o.su o.st o.ut he z'
  have hxy : OutsideReach G K x y := (reach_symm G K hx).trans hy
  have growth {v w : V} {a b : {v : V // v ∉ K}} (hv : v∈K) (hw : w∈K)
      (hlt : f v < f w) (hvu : f v < f u)
      (hva : Adjacent G v a) (hbw : Adjacent G b w) (hab : OutsideReach G K a b) :
      ∃ L g, K ⊂ L ∧ PartialOrderData G L g s u t := by
    obtain ⟨n,P,hP,h0,hn,ho⟩ := indexed_outside_path G K hab
    have h0' : Adjacent G v (P 0) := h0.symm ▸ hva
    have hn' : Adjacent G (P n) w := hn.symm ▸ hbw
    let M := imagePoints n P
    have seg : RankedSegment G K M (position n P) (n+2) v w :=
      path_segment G K hP ho h0' hn'
    obtain ⟨g,hg⟩ := insert_ranked_segment G K M f (position n P) o seg hv hw hlt hvu
    refine ⟨K∪M,g,?_,hg⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left,fun h => ?_⟩
    obtain ⟨a,ha⟩ := seg.nonempty
    exact (Finset.disjoint_left.mp seg.disjoint (h ▸ Finset.mem_union_right K ha) ha)
  have hpu' := o.penult p hp hpt hpu
  by_cases h : f p < f q
  · exact growth hp hq h hpu' (adjacent_symm G hxp) hyq hxy
  · have hn : f q < f p := by
      have hne : f p ≠ f q := fun hEq => hpq (o.inj p hp q hq hEq)
      omega
    exact growth hq hp hn (hn.trans hpu') (adjacent_symm G hyq) hxp (reach_symm G K hxy)

theorem terminal_bipolar (h3 : Cut3 G) {u t : V} (hut : u ≠ t) {e : E}
    (he : G.ends e = {u,t}) : ∃ f s, Nonempty (Bipolar G f s u t) := by
  classical
  obtain ⟨s,K,f,o⟩ := initial_partial_order G h3 hut he
  let F : Finset (Finset V) := Finset.univ.filter fun A => ∃ g, PartialOrderData G A g s u t
  have hF : F.Nonempty := ⟨K,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,o⟩⟩
  obtain ⟨K,hK,hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨f,o⟩ := (Finset.mem_filter.mp hK).2
  have hKall : K = Finset.univ := by
    by_contra hn
    obtain ⟨L,g,hKL,hg⟩ := partial_can_grow G h3 he o hn
    have hL : L ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg⟩
    exact (not_lt_of_ge (hmax L hL)) (Finset.card_lt_card hKL)
  have mem (v : V) : v ∈ K := hKall ▸ Finset.mem_univ v
  refine ⟨f,s,⟨⟨?_,o.su,o.ut,o.st,?_,?_,?_,?_,?_⟩⟩⟩
  · exact fun a b => o.inj a (mem a) b (mem b)
  · exact fun v => o.first v (mem v)
  · exact fun v => o.last v (mem v)
  · exact fun v => o.penult v (mem v)
  · intro v hv
    obtain ⟨w,_,⟨_,j,hj⟩,hw⟩ := o.preceding v (mem v) hv
    exact ⟨j,(earlier_spec G f).mpr
      ⟨(mem_ports G v j).mpr (by simp [hj]),w,by simp [hj],hw⟩⟩
  · intro v hv
    obtain ⟨w,_,⟨_,j,hj⟩,hw⟩ := o.following v (mem v) hv
    refine ⟨j,Finset.mem_sdiff.mpr ⟨(mem_ports G v j).mpr (by simp [hj]),?_⟩⟩
    intro h
    obtain ⟨_,x,hx,hlt⟩ := (earlier_spec G f).mp h
    rw [hj] at hx
    rcases (Finset.mem_insert.mp hx) with rfl|hx
    · omega
    · rw [Finset.mem_singleton.mp hx] at hlt
      omega

#print axioms terminal_bipolar
end TIR2.V80
