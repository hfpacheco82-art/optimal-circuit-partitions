import M08V87Tight
open scoped BigOperators

namespace TIR2.V87

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : OpenIncidences V}

/-- The v82 selector fiber, recorded directly on masks. All sums are
over the literal masked occurrences (four per vertex); hence real masses
are not rounded. Minimality and parity can be imposed as additional
constraints and do not enter the necessary implication. -/
structure SelectorMasks (B : OpenIncidences V) where
  A : (V → Fin 16) → ℝ
  U : (V → Fin 16) → ℝ
  A_nonnegative : ∀ M, 0 ≤ A M
  U_nonnegative : ∀ M, 0 ≤ U M
  closed_tight : ∀ M, 0 < A M → coherent (B := B) M ∧ closed M B ∧ ∑ v, price (M v) = 4
  passage_tight : ∀ M, 0 < U M →
    coherent (B := B) M ∧ (flag (M B.left) 0 = 1 ∧ flag (M B.right) 0 = 1) ∧
      ∑ v, price (M v) = 0
  unitU : ∑ M, U M = 1
  occ_degree : ∀ (v : V) (i : Fin 4),
    ∑ M ∈ Finset.univ.filter (fun M => bit (M v) i.val = 1), (A M + U M) = 1
  minority_degree : ∀ v : V,
    ∑ M ∈ Finset.univ.filter (fun M => flag (M v) 0 = 1), (A M + U M) = 1
  selector : ∀ (v : V) (i : Fin 3),
    1 ≤ ∑ M ∈ Finset.univ.filter (fun M => flag (M v) i = 1), (A M + U M)

namespace SelectorMasks
variable (L : SelectorMasks B)

def project (w : (V → Fin 16) → ℝ) (v : V) (m : Fin 16) : ℝ :=
  ∑ M ∈ Finset.univ.filter (fun M => M v = m), w M

theorem project_add (w w' : (V → Fin 16) → ℝ) (v : V) (m : Fin 16) :
    project (fun M => w M + w' M) v m = project w v m + project w' v m := by
  simp [project, Finset.sum_add_distrib]

theorem project_filter (w : (V → Fin 16) → ℝ) (v : V) (P : Fin 16 → Prop)
    [DecidablePred P] :
    ∑ m ∈ Finset.univ.filter P, project w v m =
      ∑ M ∈ Finset.univ.filter (fun M => P (M v)), w M := by
  unfold project
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.filter P)
      (fun (M : V → Fin 16) => M v) w

theorem project_total (w : (V → Fin 16) → ℝ) (v : V) :
    ∑ m, project w v m = ∑ M, w M := by
  unfold project
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) w

theorem project_nonneg (w : (V → Fin 16) → ℝ) (h : ∀ M, 0 ≤ w M) (v : V) (m : Fin 16) :
    0 ≤ project w v m := Finset.sum_nonneg (fun _ _ => h _)

def raw (o : BipolarData B) (v : V) : Raw where
  A := project L.A v
  U := project L.U v
  A_nonnegative := project_nonneg _ L.A_nonnegative v
  U_nonnegative := project_nonneg _ L.U_nonnegative v
  A_support := by
    intro m hm
    apply Finset.sum_eq_zero
    intro M hM
    have hh := (Finset.mem_filter.mp hM).2
    have hnn := L.A_nonnegative M
    by_contra hn
    obtain ⟨hc,hc',ht⟩ := L.closed_tight M (lt_of_le_of_ne hnn (Ne.symm hn))
    have hg := tight_closed_support o M hc hc' ht v
    exact hm (hh ▸ hg)
  U_support := by
    intro m hm
    apply Finset.sum_eq_zero
    intro M hM
    have hh := (Finset.mem_filter.mp hM).2
    have hnn := L.U_nonnegative M
    by_contra hn
    have hg := tight_pass_support M (L.passage_tight M (lt_of_le_of_ne hnn (Ne.symm hn))).2.2 v
    exact hm (hh ▸ hg)
  unitU := (project_total _ v).trans L.unitU
  occ_degree := by
    intro i
    simp_rw [← project_add]
    rw [project_filter]
    exact L.occ_degree v i
  minority_degree := by
    simp_rw [← project_add]
    rw [project_filter]
    exact L.minority_degree v
  selector := by
    intro i
    simp_rw [← project_add]
    rw [project_filter]
    exact L.selector v i

theorem weighted_flag_coherence (w : (V → Fin 16) → ℝ) (wn : ∀ M, 0 ≤ w M)
    (wc : ∀ M, 0 < w M → coherent (B := B) M) {v i v' j}
    (h : B.mate v i v' j) :
    ∑ M ∈ Finset.univ.filter (fun M => flag (M v) i = 1), w M =
      ∑ M ∈ Finset.univ.filter (fun M => flag (M v') j = 1), w M := by
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro M _
  by_cases hh : w M = 0
  · simp [hh]
  · rw [wc M (lt_of_le_of_ne (wn M) (Ne.symm hh)) h]

theorem closed_selection_const (u : V) (hu : u = B.left ∨ u = B.right) :
    ∑ M ∈ Finset.univ.filter (fun M => flag (M u) 0 = 1), L.A M = 0 := by
  apply Finset.sum_eq_zero
  intro M hM
  have hh := (Finset.mem_filter.mp hM).2
  by_contra hn
  have hcl := (L.closed_tight M (lt_of_le_of_ne (L.A_nonnegative M) (Ne.symm hn))).2.1
  rcases hu with hl|hr
  · subst u
    rw [hcl.1] at hh
    omega
  · subst u
    rw [hcl.2] at hh
    omega

def propagation (o : BipolarData B) : PropagationData B where
  localMass := L.raw o
  onEdge := by
    intro v i v' j h
    constructor
    · simp only [Raw.closedFlag, raw, project_filter]
      exact weighted_flag_coherence L.A L.A_nonnegative
        (fun M h => (L.closed_tight M h).1) h
    · simp only [Raw.excess, Raw.fullFlag, Raw.total, raw, ← project_add, project_filter]
      rw [weighted_flag_coherence (fun M => L.A M + L.U M)
        (fun M => add_nonneg (L.A_nonnegative M) (L.U_nonnegative M)) (fun M hh => ?_) h]
      by_cases hn : 0 < L.A M
      · exact (L.closed_tight M hn).1
      · exact (L.passage_tight M (by change 0 < L.A M + L.U M at hh; linarith)).1
  boundaryA := by
    intro v hv
    simp only [Raw.closedFlag, raw, project_filter]
    exact L.closed_selection_const v hv

def allStar : V → Fin 16 := fun _ => 8
def trioAt (v : V) : V → Fin 16 := fun w => if w = v then 7 else 0

def Canonical : Prop :=
  (L.U (allStar (V := V)) = 1 ∧ ∀ M, M ≠ allStar → L.U M = 0) ∧
  (∀ v, L.A (trioAt v) = 1) ∧ (∀ M, (∀ v, M ≠ trioAt v) → L.A M = 0)

private theorem localAzero (o : BipolarData B) (Lall : ∀ v, (L.propagation o).canonical v)
    {v : V} {i : Fin 3} {M : V → Fin 16} (hf : flag (M v) i = 1) : L.A M = 0 := by
  have hz := ((Lall v).2.2 i).1
  simp only [propagation, raw, Raw.closedFlag, project_filter] at hz
  have hM : M ∈ Finset.univ.filter (fun m : V → Fin 16 => flag (m v) i = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ M,hf⟩
  have hm := Finset.single_le_sum (f := L.A)
    (fun m _ => L.A_nonnegative m) hM
  rw [hz] at hm
  exact le_antisymm hm (L.A_nonnegative _)

private theorem localUzero (o : BipolarData B) (Lall : ∀ v, (L.propagation o).canonical v)
    {v : V} {M : V → Fin 16} (hM : M v ≠ 8) : L.U M = 0 := by
  have hz := (Lall v).2.1
  change project L.U v 8 = 1 at hz
  have ha := L.unitU
  let S := Finset.univ.filter (fun (M : V → Fin 16) => M v = 8)
  have hh : S ⊆ Finset.univ := Finset.subset_univ _
  have hu : ∑ M ∈ Finset.univ \ S, L.U M = 0 := by
    have H := Finset.sum_sdiff (f := L.U) hh
    change (∑ M ∈ Finset.univ \ S, L.U M) + project L.U v 8 = ∑ M, L.U M at H
    rw [hz,ha] at H
    linarith
  exact ((Finset.sum_eq_zero_iff_of_nonneg (fun m _ => L.U_nonnegative m)).mp hu) M
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hM (Finset.mem_filter.mp h).2⟩)

private theorem closed_positive_is_trio (o : BipolarData B)
    (Lall : ∀ v, (L.propagation o).canonical v) {M : V → Fin 16}
    (hpos : 0 < L.A M) : ∃ v, M = trioAt v := by
  classical
  have hcl := (L.closed_tight M hpos).2.2
  have hv (v : V) : M v = 0 ∨ M v = 7 := by
    have tbl : ∀ m : Fin 16, (∀ i : Fin 3, flag m i ≠ 1) → m = 0 ∨ m = 7 := by decide
    exact tbl _ (fun i h => (ne_of_gt hpos) (L.localAzero o Lall h))
  have hz : ∃ v, M v = 7 := by
    by_contra! h
    have hh : ∀ v, price (M v) = 0 := fun v => by
      rw [(hv v).resolve_right (h v)]
      decide
    simp [hh] at hcl
  obtain ⟨v,hv7⟩ := hz
  refine ⟨v,funext (fun w => ?_)⟩
  by_cases hwv : w = v
  · subst w
    simp [trioAt,hv7]
  · simp only [trioAt, hwv, if_false]
    apply (hv w).resolve_right
    intro hw7
    have ht := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({w,v} : Finset V) ⊆ Finset.univ from Finset.subset_univ _)
      (f := fun u => price (M u)) (by intro a _ _; omega)
    rw [Finset.sum_insert (by simpa using hwv), Finset.sum_singleton,hcl,hw7,hv7] at ht
    have h7 : price 7 = 4 := by decide
    omega

theorem canonical_of_local (o : BipolarData B)
    (Lall : ∀ v, (L.propagation o).canonical v) : L.Canonical := by
  classical
  have us (M : V → Fin 16) (hn : M ≠ allStar) : L.U M = 0 := by
    have hv : ∃ v, M v ≠ 8 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨v,hv⟩ := hv
    exact L.localUzero o Lall hv
  have hs : L.U allStar = 1 := by
    have hsum : ∑ M, L.U M = L.U allStar :=
      Finset.sum_eq_single allStar (fun m _ h => us m h)
        (fun h => False.elim (h (Finset.mem_univ _)))
    rw [← hsum,L.unitU]
  refine ⟨⟨hs,us⟩, ?_, ?_⟩
  · intro v
    have hh := (Lall v).1
    change project L.A v 7 = 1 at hh
    have eq : project L.A v 7 = L.A (trioAt v) := by
      apply Finset.sum_eq_single
      · intro M hm hn
        by_contra nz
        have hp := lt_of_le_of_ne (L.A_nonnegative M) (Ne.symm nz)
        obtain ⟨w,rfl⟩ := L.closed_positive_is_trio o Lall hp
        by_cases he : w = v
        · exact hn (he ▸ rfl)
        · have hs' := (Finset.mem_filter.mp hm).2
          have hvw : v ≠ w := Ne.symm he
          simp [trioAt,hvw] at hs'
      · intro hn
        exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [trioAt]⟩))
    exact eq.symm.trans hh
  · intro M hM
    refine le_antisymm (le_of_not_gt (fun hp => ?_)) (L.A_nonnegative M)
    obtain ⟨v,hv⟩ := L.closed_positive_is_trio o Lall hp
    exact hM v hv

/-- Literal zero-excess implication. Conditions concerning all odd rows
can strengthen the fiber but are not used in this implication. -/
theorem literal_zero_excess (o : BipolarData B)
    (hconn : ∀ v, Relation.ReflTransGen B.adj B.left v)
    (hz : ∀ v, (L.propagation o).allZero v) : L.Canonical :=
  L.canonical_of_local o ((L.propagation o).zero_all_vertices hconn hz)

/-- Necessity in the selector fiber with variables indexed by literal masks. -/
theorem literal_singleton_disconnection (o : BipolarData B) {u v i j}
    (hs : (L.propagation o).singletonData u v i j) (he : B.mate u i v j)
    (notClosed : ¬ ((u = B.left ∧ v = B.right) ∨ (u = B.right ∧ v = B.left))) :
    ¬ B.pointed u v :=
  (L.propagation o).singleton_disconnection hs he notClosed

theorem literal_canonical_excess_zero (o : BipolarData B) (hc : L.Canonical) :
    ∀ v i, ((L.propagation o).localMass v).excess i = 0 := by
  intro v i
  change (L.raw o v).excess i = 0
  simp only [Raw.excess, Raw.fullFlag, Raw.total, raw, ← project_add, project_filter]
  have h8 : ∀ i : Fin 3, flag 8 i = 1 := by decide
  have ht : ∀ i : Fin 3, flag 7 i = 0 ∧ flag 0 i = 0 := by decide
  let S := Finset.univ.filter (fun (M : V → Fin 16) => flag (M v) i = 1)
  have hs : allStar ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h8 i⟩
  have a0 (M : V → Fin 16) (hm : M ∈ S) : L.A M = 0 := by
    apply hc.2.2
    intro w h
    subst M
    have hh := (Finset.mem_filter.mp hm).2
    simp only [trioAt] at hh
    split_ifs at hh <;> have hz := ht i <;> omega
  have eq : ∑ M ∈ S, (L.A M + L.U M) = L.A allStar + L.U allStar := by
    apply Finset.sum_eq_single
    · intro M hm hn
      rw [a0 M hm,hc.1.2 M hn,add_zero]
    · intro hn
      exact False.elim (hn hs)
  change ((∑ M ∈ S, (L.A M + L.U M)) - 1) / 2 = 0
  rw [eq,a0 allStar hs,hc.1.1]
  ring

/-- All interface readings, with two copies of each internal edge and its
    external terminal copies zero. Vanishing is equivalent to canonicity. -/
def incidenceAggregate (o : BipolarData B) : ℝ :=
  ∑ v, ∑ i : Fin 3, ((L.propagation o).localMass v).excess i

theorem literal_aggregate_iff (o : BipolarData B)
    (hconn : ∀ v, Relation.ReflTransGen B.adj B.left v) :
    L.incidenceAggregate o = 0 ↔ L.Canonical := by
  constructor
  · intro h
    apply L.literal_zero_excess o hconn
    intro v
    have all (v : V) := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
      Finset.sum_nonneg (fun i _ => ((L.propagation o).localMass v).excess_nonneg i))).mp h v
      (Finset.mem_univ _)
    have h' (i : Fin 3) := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => ((L.propagation o).localMass v).excess_nonneg i)).mp (all v) i (Finset.mem_univ _)
    exact ⟨h' 1,h' 2⟩
  · intro hc
    simp [incidenceAggregate, L.literal_canonical_excess_zero o hc]

end SelectorMasks
end
end TIR2.V87
