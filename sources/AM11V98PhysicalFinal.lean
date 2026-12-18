import AM11V98PhysicalDistance

namespace TIR2.V88.Separators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.CP07.V96 AM11.V98
open scoped symmDiff BigOperators
open Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)
variable (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
variable (hopen : ∀ i, ¬ Ends (M := M) s t i) (x : Copy L)

def physicalPartition (A : Finset I) : CP07V98.Partition (V × Fin 4) :=
  fromOwners (chosenOwner M L N sym irr A) (cell M L A x)
    (chosenOwner_surjective M L N sym irr cub bc hs hopen A)

variable (A B : Finset I)

include cub bc hs hopen in
private theorem full_counts (c : PhysicalOverlap M L N sym irr A B) :
    let l := chosenOwner M L N sym irr A
    let r := chosenOwner M L N sym irr B
    let Q := componentCounts l r (cell M L A x) (cell M L B x) c
    Q.left = Q.right ∧ Q.A = 2 * seamCount M L N sym irr A B c := by
  let hc := enlarge_connected_of_open L sym irr cub bc hs hopen
  apply exact_component_counts_of_markers M L N sym irr A B hc x
  · intro r hr
    simpa [regionNumber,Fintype.card_subtype] using (marker_region_card M L hc A B hr)
  · intro r hr
    have H := marker_region_card M L hc B A (by simpa only [Finset.inter_comm B A] using hr)
    simpa [regionNumber,Fintype.card_subtype,symmDiff_comm B A,Finset.inter_comm B A] using H

instance overlapFintype : Fintype (PhysicalOverlap M L N sym irr A B) :=
  Fintype.ofSurjective (overlap M L N sym irr A B) Quotient.mk''_surjective

theorem seamCount_sum :
    ∑ c, seamCount M L N sym irr A B c = (A ∆ B).card := by
  unfold seamCount
  simpa using Finset.sum_card_fiberwise_eq_card_filter (A ∆ B)
    (Finset.univ : Finset (PhysicalOverlap M L N sym irr A B)) (seamComp M L N sym irr A B)

/-- Exact v98 distance of the physically constructed partitions obtained
from the same full split. The common lift x is the opening piece when
chosen as in lift_identifies_passage. -/
theorem physical_family_radius :
    CP07V98.radius (physicalPartition M L N sym irr cub bc hs hopen x A)
      (physicalPartition M L N sym irr cub bc hs hopen x B) = (2 * (A ∆ B).card : ℝ) := by
  unfold physicalPartition
  rw [balanced_radius_fromOwners _ _ _ _ _ _
    (fun c => (full_counts M L N sym irr cub bc hs hopen x A B c).1)]
  unfold cap
  simp_rw [(fun c => (full_counts M L N sym irr cub bc hs hopen x A B c).2),
    ← Finset.mul_sum,seamCount_sum]
  push_cast
  rfl

theorem physical_family_debt (C : Finset I) :
    CP07V98.radius (physicalPartition M L N sym irr cub bc hs hopen x A)
      (physicalPartition M L N sym irr cub bc hs hopen x B) +
    CP07V98.radius (physicalPartition M L N sym irr cub bc hs hopen x B)
      (physicalPartition M L N sym irr cub bc hs hopen x C) -
    CP07V98.radius (physicalPartition M L N sym irr cub bc hs hopen x A)
      (physicalPartition M L N sym irr cub bc hs hopen x C) =
      (4 * ((A ∆ B) ∩ (B ∆ C)).card : ℝ) := by
  simp_rw [physical_family_radius]
  have h := CP07V98.symmDiff_transport A B C
  have H := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at H
  linarith

theorem physical_family_passage_changes :
    (physicalPartition M L N sym irr cub bc hs hopen x A).passage ≠
      (physicalPartition M L N sym irr cub bc hs hopen x B).passage ↔
      0 < regionNumber M L A B (trim (A ∩ B) x.bits) := by
  let l := chosenOwner M L N sym irr A
  let r := chosenOwner M L N sym irr B
  let u := cell M L A x
  let v := cell M L B x
  let c₀ : OverlapComponents l r := overlapComponent l r (.inl u)
  have hc : overlapComponent l r (.inr v) = c₀ := (cell_anchor M L N sym irr A B x).symm
  let cs := (Finset.univ.toList : List (OverlapComponents l r)).map (componentCounts l r u v)
  have active (c : OverlapComponents l r) :
      (componentCounts l r u v c).active = true ↔
        c = c₀ ∧ 0 < (componentCounts l r u v c₀).A := by
    have H := count_free l r u v c
    change _ ↔ c₀ = c ∨ _ at H
    rw [hc,or_self] at H
    have bal := (full_counts M L N sym irr cub bc hs hopen x A B c₀).1
    unfold ComponentCounts.active
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨hf,hp⟩
      have hh := (H.mp hf).symm
      subst c
      refine ⟨rfl,?_⟩
      simp only [ComponentCounts.A,hf,if_true]
      change (componentCounts l r u v c₀).left = (componentCounts l r u v c₀).right at bal
      omega
    · rintro ⟨rfl,hp⟩
      have hf := H.mpr rfl
      refine ⟨hf,?_⟩
      simp only [ComponentCounts.A,hf,if_true] at hp
      exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)
  have act : hasActivity cs = true ↔ 0 < (componentCounts l r u v c₀).A := by
    simp only [cs,hasActivity,List.any_eq_true,List.mem_map,Finset.mem_toList,Finset.mem_univ,
      true_and,exists_exists_eq_and,active]
    exact ⟨fun ⟨c,_,h⟩ => h,fun h => ⟨c₀,rfl,h⟩⟩
  have cap := (full_counts M L N sym irr cub bc hs hopen x A B c₀).2
  have count : seamCount M L N sym irr A B c₀ = regionNumber M L A B (trim (A ∩ B) x.bits) := by
    unfold seamCount regionNumber
    congr 1
    ext j
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    have H := overlap_iff_marker M L N sym irr A B
      (enlarge_connected_of_open L sym irr cub bc hs hopen)
      (.inl (cell M L A (bridgeCopy L j false))) (.inl (cell M L A x))
    change seamComp M L N sym irr A B j = c₀ ↔ _ at H
    change seamComp M L N sym irr A B j = c₀ ↔ _
    -- The predicates outside the symmDiff are irrelevant, but the
    -- common-deletion bit itself already agrees for a false bridge.
    show seamComp M L N sym irr A B j = c₀ ↔ seamRegion L (A ∩ B) j = trim (A ∩ B) x.bits
    simpa only [markerBoth,Sum.elim_inl,marker_cell,Sum.inl.injEq,seamRegion] using H
  have P : (physicalPartition M L N sym irr cub bc hs hopen x A).passage =
      (physicalPartition M L N sym irr cub bc hs hopen x B).passage ↔
        ∀ e, l e = u ↔ r e = v := by
    unfold physicalPartition
    rw [fromOwners_passage,fromOwners_passage]
    exact Finset.ext_iff.trans (by simp only [mem_fibres]; rfl)
  have hh : hasActivity cs = true ↔ 0 < regionNumber M L A B (trim (A ∩ B) x.bits) := by
    change (componentCounts l r u v c₀).A = _ at cap
    rw [act,cap,count]
    omega
  exact P.not.trans ((has_activity_exact l r u v).symm.trans hh)

/-- The actual closed-piece reading differences have step one exactly
when the physical passage changes. The observation ranges over original
physical occurrences, with no global parity restriction imposed here. -/
theorem physical_family_spectrum (z : ℤ) :
    let P := physicalPartition M L N sym irr cub bc hs hopen x A
    let Q := physicalPartition M L N sym irr cub bc hs hopen x B
    (∃ H : Finset (V × Fin 4), P.count H - Q.count H = (z : ℝ)) ↔
      if 0 < regionNumber M L A B (trim (A ∩ B) x.bits) then
        TIR2.CP07.V96.I (2 * (A ∆ B).card) (2 * (A ∆ B).card) z
      else EvenI (2 * (A ∆ B).card) (2 * (A ∆ B).card) z := by
  intro P Q
  let l := chosenOwner M L N sym irr A
  let r := chosenOwner M L N sym irr B
  let u := cell M L A x
  let v := cell M L B x
  let cs := (Finset.univ.toList : List (OverlapComponents l r)).map (componentCounts l r u v)
  have read_eq (H : Finset (V × Fin 4)) :
      P.count H - Q.count H = ((closedLeft l u H).card - (closedRight r v H).card : ℤ) := by
    change (fromOwners l u _).count H - (fromOwners r v _).count H = _
    rw [count_fromOwners,count_fromOwners_right]
    push_cast
    rfl
  have E : (∃ H : Finset (V × Fin 4), P.count H - Q.count H = (z : ℝ)) ↔
      ∃ H, (closedLeft l u H).card - ((closedRight r v H).card : ℤ) = z := by
    simp only [read_eq,Int.cast_inj]
  have atotal : totalA cs = 2 * (A ∆ B).card := by
    calc
      _ = ∑ c : OverlapComponents l r, (componentCounts l r u v c).A :=
        totalA_eq_sum l r u v
      _ = ∑ c : PhysicalOverlap M L N sym irr A B, 2 * seamCount M L N sym irr A B c := by
        apply Finset.sum_congr rfl
        intro c _
        exact (full_counts M L N sym irr cub bc hs hopen x A B c).2
      _ = _ := by rw [← Finset.mul_sum,seamCount_sum]
  have etotal : totalB cs = totalA cs := by
    have H (c : OverlapComponents l r) :
        (componentCounts l r u v c).B = (componentCounts l r u v c).A := by
      have h : (componentCounts l r u v c).left = (componentCounts l r u v c).right :=
        (full_counts M L N sym irr cub bc hs hopen x A B c).1
      simp only [ComponentCounts.A,ComponentCounts.B,h]
    simp only [cs,totalA,totalB,List.map_map,Function.comp_def,H]
  have eqPass : (∀ e, l e = u ↔ r e = v) ↔ P.passage = Q.passage := by
    change _ ↔ (fromOwners l u _).passage = (fromOwners r v _).passage
    rw [fromOwners_passage,fromOwners_passage]
    exact (Finset.ext_iff.trans (by simp only [mem_fibres])).symm
  have contrast : ¬ (∀ e, l e = u ↔ r e = v) ↔
      0 < regionNumber M L A B (trim (A ∩ B) x.bits) :=
    eqPass.not.trans (physical_family_passage_changes M L N sym irr cub bc hs hopen x A B)
  rw [E]
  have S := literal_closed_difference_spectrum l r u v z
  dsimp only at S
  by_cases h : ∀ e, l e = u ↔ r e = v
  · have S' : (∃ H, (closedLeft l u H).card - ((closedRight r v H).card : ℤ) = z) ↔
        EvenI (totalA cs) (totalB cs) z := by
      simpa only [if_pos h] using S
    rw [S',etotal,atotal,if_neg (contrast.not.mp (not_not.mpr h))]
  · have S' : (∃ H, (closedLeft l u H).card - ((closedRight r v H).card : ℤ) = z) ↔
        TIR2.CP07.V96.I (totalA cs) (totalB cs) z := by
      simpa only [if_neg h] using S
    rw [S',etotal,atotal,if_pos (contrast.mp h)]

#print axioms physical_family_spectrum
/-- The selected opening is genuine: the same lifted deleted edge
selects the unique port-reading column simultaneously for all choices.
The radius and passage-change theorem therefore applies to precisely
the v88 witnesses in the original problem, not another partition. -/
theorem physical_family_of_opening :
    ∃ x y : Copy L, x.orig = s ∧ y.orig = t ∧ x.bits = y.bits ∧
      (∀ A : Finset I, ∀ j : Fin 3, N.nbr s j = t →
        ∀ c : SelectIndex M L A, flagAt (allColumn N sym c s) j = true ↔ c = cell M L A x) ∧
      (∀ A B : Finset I, CP07V98.radius
        (physicalPartition M L N sym irr cub bc hs hopen x A)
        (physicalPartition M L N sym irr cub bc hs hopen x B) = (2 * (A ∆ B).card : ℝ)) ∧
      (∀ A B : Finset I,
        ((physicalPartition M L N sym irr cub bc hs hopen x A).passage ≠
          (physicalPartition M L N sym irr cub bc hs hopen x B).passage) ↔
            0 < regionNumber M L A B (trim (A ∩ B) x.bits)) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := liftedEdge L sym hs
  exact ⟨x,y,hx,hy,hxy.2,fun A j hj =>
    lift_identifies_passage M L N sym irr hopen A x y hx hy hxy.2 j hj,
    physical_family_radius M L N sym irr cub bc hs hopen x,
    physical_family_passage_changes M L N sym irr cub bc hs hopen x⟩

#print axioms physical_family_passage_changes
#print axioms physical_family_of_opening
#print axioms physical_family_radius
#print axioms physical_family_debt
end
end TIR2.V88.Separators
