import M08V87Numbering
import M08V87PartitionFiber
import M08V88BuildRead
import M08V88ActualCube

open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators TIR2.Amigo05.V70
namespace TIR2.V87.NetworkOpening

noncomputable section
universe u v w
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E}
variable {s t : V} {q : E}
variable (ell : Labels G s t q) (hst : s ≠ t) (he : G.ends q = {s,t})

private theorem net_irrefl : Irreflexive (Adjacent G) := fun _ h => h.1 rfl

private theorem mate_nbr {v w : V} {i j : Fin 3} (h : (incidence ell hst he).mate v i w j) :
    (numbering ell).nbr v i = w ∧ (numbering ell).nbr w j = v := by
  let N := numbering ell
  have E1 := numbering_ends ell v i
  have E2 := numbering_ends ell w j
  have e : (ell.edge v i).val = (ell.edge w j).val := h.2.1
  have H := E1.symm.trans ((congrArg G.ends e).trans E2)
  have hw : w ∈ ({v,N.nbr v i} : Finset V) := H.symm ▸ (by simp)
  have hv : v ∈ ({w,N.nbr w j} : Finset V) := H ▸ (by simp)
  exact ⟨(Finset.mem_singleton.mp ((Finset.mem_insert.mp hw).resolve_left h.1.symm)).symm,
    (Finset.mem_singleton.mp ((Finset.mem_insert.mp hv).resolve_left h.1)).symm⟩

include he in
private theorem edge_not_selected {u v : V} (hsplit : SplitEdge (Adjacent G) u v)
    {e : E} (hed : G.ends e = {u,v}) (hq : e ≠ q) :
    ∀ i, ¬ Ends (M := singletonSplit hsplit) s t i := by
  intro i h
  have eq : ({s,t} : Finset V) = {u,v} := by
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · change s = u at h₁
      change t = v at h₂
      simp [h₁,h₂]
    · change s = v at h₁
      change t = u at h₂
      rw [h₁,h₂,Finset.pair_comm]
  exact hq (G.simple (hed.trans (he.trans eq).symm))

private theorem flag_of_mask (m : Mask) (i : Fin 3) :
    flag (maskOf (hasPoint m)) i = (flagAt m i).toNat := by
  rw [mask_flag_convert]
  cases flagAt m i <;> decide

private theorem bit_of_mask (m : Mask) (i : Fin 4) :
    bit (maskOf (hasPoint m)) i.val = (hasPoint m i).toNat := by
  rw [bit_maskOf]
  cases hasPoint m i <;> decide

private theorem zero_of_mask (m : Mask) : maskOf (hasPoint m) = 0 ↔ m = zeroMask := by
  rcases m with ⟨b₀,b₁,b₂,b₃⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

/-- The selected splits supply exactly one indicator partition of physical
masks; no feasibility or bridge hypothesis is assumed in this construction. -/
theorem graph_partition_exists {I : Type w} [Fintype I] [DecidableEq I]
    (M : SplitSpec (I := I) (Adjacent G)) (bc : Biconn (Adjacent G))
    (hno : ∀ i, ¬ Ends (M := M) s t i) :
    ∃ (C : Type (max u w)) (_ : Fintype C) (_ : DecidableEq C)
      (P : RawPartition (incidence ell hst he) C),
      (flag (P.mask P.through s) 0 = 1 ∧ flag (P.mask P.through t) 0 = 1) ∧
      (∀ c, ∃ mask : V → Mask, P.mask c = (fun x => maskOf (hasPoint (mask x))) ∧
        MinimalOpen (numbering ell) (Enabled s t) mask) ∧
      ∀ w i, (∑ c, flag (P.mask c w) i) =
        @ite Nat (∃ a : I, Ends (M := M) w ((numbering ell).nbr w i) a)
          (Classical.propDecidable _) 3 1 := by
  classical
  let N := numbering ell
  let sy : Symmetric (Adjacent G) := fun _ _ h => adjacent_symm G h
  let ir := net_irrefl (G := G)
  let cb := network_cubic ell
  let L' := labels M sy cb bc
  let C := AllIndex L'
  let col (c : C) (w : V) := allColumn N sy c w
  let m (c : C) (w : V) := maskOf (hasPoint (col c w))
  have hs : Adjacent G s t := ⟨hst,q,he⟩
  have hS : N.nbr s 0 = t := numbering_terminal_left ell he
  have hT : N.nbr t 0 = s := numbering_terminal_right ell he
  have hnotSelS : ∀ i, ¬ Ends (M := M) s (N.nbr s 0) i := by simpa [hS] using hno
  have coh (c : C) : OpenCoh N (fun _ _ => True) (col c) := by
    rcases c with b|j|a
    · exact piece_coh N _ b.val
    · exact DMask_coherent N sy ir j _
    · intro v w j k hv hw _
      change flagAt (TMask a.val v) j = flagAt (TMask a.val w) k
      simp
  obtain ⟨through,hthrough,hone⟩ := unselected_read (L := L') N sy ir s 0 hnotSelS
  have fixed (c : C) : flagAt (col c t) 0 = flagAt (col c s) 0 :=
    (coh c) t s 0 0 hT hS trivial
  let hex : RawPartition (incidence ell hst he) C := {
    mask := m
    through := through
    matchEdge := by
      intro c a i b j hh
      obtain ⟨hi,hj⟩ := mate_nbr ell hst he hh
      simp only [m,flag_of_mask]
      rw [(coh c) a b i j hi hj trivial]
    matchPort := by
      intro c hc
      have hh := Bool.eq_false_of_not_eq_true (fun h => hc (hone c h))
      change flag (m c s) 0 = 0 ∧ flag (m c t) 0 = 0
      exact ⟨by simp [m,flag_of_mask,col,hh], by simp only [m,flag_of_mask,fixed c]; exact congrArg Bool.toNat hh⟩
    count := num_columns_after_open (L := L') sy ir cb bc hs hno
    nonempty := by
      intro c
      have hm := (allColumn_minimal_after_open (L := L') N sy ir cb bc hs hno c).2.1
      obtain ⟨x,hx⟩ := hm
      exact ⟨x, fun h => hx ((zero_of_mask _).mp h)⟩
    cover := by
      intro w j
      have hx : ∃! c : C, hasPoint (col c w) j = true := allColumn_cover (L := L') N sy ir w j
      obtain ⟨c,hc,hu⟩ := hx
      have F (a : C) : bit (m a w) j.val = if a = c then 1 else 0 := by
        by_cases he : a = c
        · subst a
          simp [m,bit_of_mask,col,hc]
        · have hz := Bool.eq_false_of_not_eq_true (fun k => he (hu a k))
          simp [he,m,bit_of_mask,col,hz]
      simp_rw [F]
      rw [← Finset.sum_filter,show Finset.univ.filter (fun a : C => a = c) = {c} by ext; simp]
      simp
  }
  have ht : flag (hex.mask hex.through s) 0 = 1 ∧ flag (hex.mask hex.through t) 0 = 1 := by
    change flag (m through s) 0 = 1 ∧ flag (m through t) 0 = 1
    simp [m,flag_of_mask,fixed through,col,hthrough]
  refine ⟨C,inferInstance,Classical.decEq C,hex,ht,?_,?_⟩
  · intro c
    exact ⟨col c,rfl,allColumn_minimal_after_open (L := L') N sy ir cb bc hs hno c⟩
  · intro w i
    have H (c : C) : flag (hex.mask c w) i = (flagAt (col c w) i).toNat :=
      flag_of_mask _ _
    have sumEq : (∑ c : C, flag (hex.mask c w) i) =
        (Finset.univ.filter (fun c : C => flagAt (col c w) i)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro c _
      rw [H]
      cases flagAt (col c w) i <;> decide
    rw [sumEq]
    by_cases h : ∃ a : I, Ends (M := M) w (N.nbr w i) a
    · obtain ⟨a,ha⟩ := h
      rw [read_count_when_selected N sy ir w i a ha]
      rw [if_pos ⟨a,ha⟩]
    · have hh : ∀ a : I, ¬ Ends (M := M) w (N.nbr w i) a := fun a ha => h ⟨a,ha⟩
      rw [read_count_when_unselected N sy ir w i hh]
      rw [if_neg h]

/-- Every subset of pair-disjoint adjacent separators has one selector-fiber
    point with those, and only those, physical edges at unit excess. -/
theorem selector_graph_partition_exists {I : Type w} [Fintype I] [DecidableEq I]
    (M : SplitSpec (I := I) (Adjacent G)) (bc : Biconn (Adjacent G))
    (hno : ∀ i, ¬ Ends (M := M) s t i)
    (o : BipolarData (incidence ell hst he)) :
    ∃ L : SelectorMasks (incidence ell hst he),
      FullRows L ∧ ∀ e', PhysicalReadout.physical ell hst he o L e' =
        if ∃ a : I, G.ends e' = {M.left a,M.right a} then 1 else 0 := by
  classical
  obtain ⟨C,iC,dC,P,ht,_,hreads⟩ := graph_partition_exists ell hst he M bc hno
  letI : Fintype C := iC
  letI : DecidableEq C := dC
  let Q := P.toSelector o ht
  refine ⟨Q,P.toSelector_full o ht,?_⟩
  intro e'
  obtain ⟨w,i,hw⟩ := label_exists ell e'
  rw [PhysicalReadout.physical_eq ell hst he o Q hw]
  change (((P.toSelector o ht).propagation o).localMass w).excess i = _
  rw [P.selector_excess_half o ht,hreads]
  let N := numbering ell
  let z := N.nbr w i
  have Hends : G.ends e' = {w,z} := hw ▸ numbering_ends ell w i
  have hn : w ≠ z := (adjPort N w i).1
  have split_iff (a : I) : Ends (M := M) w z a ↔ G.ends e' = {M.left a,M.right a} := by
    constructor
    · intro h
      rw [Hends]
      rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · simp [h₁,h₂]
      · rw [h₁,h₂,Finset.pair_comm]
    · intro he'
      have h := Hends.symm.trans he'
      have hu : w = M.left a ∨ w = M.right a := by
        have hh : w ∈ ({M.left a,M.right a} : Finset V) := h ▸ (by simp)
        simpa using hh
      have hv : z = M.left a ∨ z = M.right a := by
        have hh : z ∈ ({M.left a,M.right a} : Finset V) := h ▸ (by simp)
        simpa using hh
      rcases hu with hw'|hw' <;> rcases hv with hz'|hz'
      · exact (hn (hw'.trans hz'.symm)).elim
      · exact .inl ⟨hw',hz'⟩
      · exact .inr ⟨hw',hz'⟩
      · exact (hn (hw'.trans hz'.symm)).elim
  by_cases hh : ∃ a : I, Ends (M := M) w (N.nbr w i) a
  · have hh' : ∃ a : I, G.ends e' = {M.left a,M.right a} :=
      hh.imp (fun a h => (split_iff a).mp h)
    rw [if_pos hh,if_pos hh']
    norm_num
  · have hh' : ¬ ∃ a : I, G.ends e' = {M.left a,M.right a} :=
      fun h => hh (h.imp (fun a h' => (split_iff a).mpr h'))
    rw [if_neg hh,if_neg hh']
    norm_num

theorem selector_singleton_exists
    (bc : Biconn (Adjacent G)) (o : BipolarData (incidence ell hst he))
    {u' v' : V} {e : E} (hsplit : SplitEdge (Adjacent G) u' v')
    (hed : G.ends e = {u',v'}) (hq : e ≠ q) :
    ∃ L : SelectorMasks (incidence ell hst he),
      FullRows L ∧ ∀ e', PhysicalReadout.physical ell hst he o L e' = if e' = e then 1 else 0 := by
  classical
  obtain ⟨L,hFull,hL⟩ := selector_graph_partition_exists ell hst he (singletonSplit hsplit) bc
    (edge_not_selected he hsplit hed hq) o
  refine ⟨L,hFull,fun e' => ?_⟩
  rw [hL]
  have iff' : (∃ a : Unit, G.ends e' = {(singletonSplit hsplit).left a,(singletonSplit hsplit).right a}) ↔ e' = e := by
    constructor
    · rintro ⟨a,ha⟩
      apply G.simple
      exact ha.trans hed.symm
    · rintro rfl
      exact ⟨(),hed⟩
  by_cases h : e' = e
  · rw [if_pos (iff'.mpr h),if_pos h]
  · rw [if_neg (fun hn => h (iff'.mp hn)),if_neg h]

/-- Complete v87 characterization on the original cubic graph.  Both
    fibers have the same singleton supports; the existence direction
    produces an integral point of the complete fiber at excess one. -/
theorem singleton_full_iff
    (bc : Biconn (Adjacent G)) (o : BipolarData (incidence ell hst he))
    {u' v' : V} {e : E} (hed : G.ends e = {u',v'}) (hq : e ≠ q) :
    (¬ Conn (Adjacent G) (DeleteTwo u' v')) ↔
      ∃ L : SelectorMasks (incidence ell hst he),
        FullRows L ∧ 0 < PhysicalReadout.physical ell hst he o L e ∧
        ∀ e', e' ≠ e → PhysicalReadout.physical ell hst he o L e' = 0 := by
  have huv : u' ≠ v' := by
    intro heq
    have hc := G.loopless e
    rw [hed,heq] at hc
    simp at hc
  constructor
  · intro hn
    obtain ⟨L,hF,hL⟩ :=
      selector_singleton_exists ell hst he bc o ⟨⟨huv,e,hed⟩,hn⟩ hed hq
    exact ⟨L,hF,by simpa [hL],fun e' hn => by simp [hL,hn]⟩
  · rintro ⟨L,_,hpos,hrest⟩
    exact PhysicalReadout.graph_physical_singleton_necessity ell hst he o L hed huv hq hpos hrest

theorem singleton_selector_iff
    (bc : Biconn (Adjacent G)) (o : BipolarData (incidence ell hst he))
    {u' v' : V} {e : E} (hed : G.ends e = {u',v'}) (hq : e ≠ q) :
    (¬ Conn (Adjacent G) (DeleteTwo u' v')) ↔
      ∃ L : SelectorMasks (incidence ell hst he),
        0 < PhysicalReadout.physical ell hst he o L e ∧
        ∀ e', e' ≠ e → PhysicalReadout.physical ell hst he o L e' = 0 := by
  have huv : u' ≠ v' := by
    intro heq
    have hc := G.loopless e
    rw [hed,heq] at hc
    simp at hc
  constructor
  · intro hn
    obtain ⟨L,_,hl⟩ := (singleton_full_iff ell hst he bc o hed hq).mp hn
    exact ⟨L,hl⟩
  · rintro ⟨L,hpos,hrest⟩
    exact PhysicalReadout.graph_physical_singleton_necessity ell hst he o L hed huv hq hpos hrest

end
end TIR2.V87.NetworkOpening
