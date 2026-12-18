import AM11V98OverlapClassify
import AM11V98OverlapCounts
import AM11V98PhysicalOpen
import CP07V98Transport
import AM11V98MarkerCounts

namespace TIR2.V88.Separators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.CP07.V96 AM11.V98
open scoped symmDiff BigOperators
open Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)
variable (A B : Finset I)

abbrev PhysicalOverlap := OverlapComponents (chosenOwner M L N sym irr A) (chosenOwner M L N sym irr B)

def seamComp (i : I) : PhysicalOverlap M L N sym irr A B :=
  overlap M L N sym irr A B (.inl (cell M L A (bridgeCopy L i false)))

def seamCount (c : PhysicalOverlap M L N sym irr A B) : ℕ :=
  ((A ∆ B).filter fun i => seamComp M L N sym irr A B i = c).card

def regionNumber (r : I → Bool) : ℕ :=
  ((A ∆ B).filter fun i => seamRegion L (A ∩ B) i = r).card

theorem marker_isolated_single {S T : Finset I} {m : I ⊕ V}
    (h : ∃ c : SelectIndex M L S ⊕ SelectIndex M L T, markerBoth M L S T c = .inr m) :
    ((Finset.univ : Finset (SelectIndex M L S)).filter
        fun c => marker M L S T c = .inr m).card = 1 ∧
    ((Finset.univ : Finset (SelectIndex M L T)).filter
        fun c => marker M L T S c = .inr m).card = 1 := by
  obtain ⟨a,ha⟩ := h
  have one {S T : Finset I} {m : I ⊕ V}
      (hex : ∃ c : SelectIndex M L S, marker M L S T c = .inr m) :
      ((Finset.univ : Finset (SelectIndex M L S)).filter
        fun c => marker M L S T c = .inr m).card = 1 := by
    obtain ⟨c,hc⟩ := hex
    have H (b : SelectIndex M L S) (hb : marker M L S T b = .inr m) : b = c := by
      cases m with
      | inl i =>
        obtain ⟨hs,ht,eqb⟩ := (marker_residual_iff M L S T b i).mp hb
        obtain ⟨_,_,eqc⟩ := (marker_residual_iff M L S T c i).mp hc
        exact eqb.trans eqc.symm
      | inr v =>
        obtain ⟨hs,ht,eqb⟩ := (marker_trio_iff M L S T b v).mp hb
        obtain ⟨_,_,eqc⟩ := (marker_trio_iff M L S T c v).mp hc
        exact eqb.trans eqc.symm
    have hf : (Finset.univ.filter fun q => marker M L S T q = .inr m) = {c} := by
      ext b; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨H b,fun h => h.symm ▸ hc⟩
    rw [hf,Finset.card_singleton]
  suffices hh : (∃ c : SelectIndex M L S, marker M L S T c = .inr m) ∧
      (∃ c : SelectIndex M L T, marker M L T S c = .inr m) from ⟨one hh.1,one hh.2⟩
  rcases a with a|a
  · cases m with
    | inl i =>
      obtain ⟨hs,ht,_⟩ := (marker_residual_iff M L S T a i).mp ha
      exact ⟨⟨a,ha⟩,⟨_,marker_residual_common M L T S i ht hs⟩⟩
    | inr v =>
      obtain ⟨hs,ht,_⟩ := (marker_trio_iff M L S T a v).mp ha
      exact ⟨⟨a,ha⟩,⟨_,marker_trio_common M L T S v ht hs⟩⟩
  · cases m with
    | inl i =>
      obtain ⟨ht,hs,_⟩ := (marker_residual_iff M L T S a i).mp ha
      exact ⟨⟨_,marker_residual_common M L S T i hs ht⟩,⟨a,ha⟩⟩
    | inr v =>
      obtain ⟨ht,hs,_⟩ := (marker_trio_iff M L T S a v).mp ha
      exact ⟨⟨_,marker_trio_common M L S T v hs ht⟩,⟨a,ha⟩⟩

variable {O : V → V → Prop}
variable (hconn : ∀ x y, Relation.ReflTransGen (enlarged L O) x y)
variable (x : Copy L)

include hconn in
theorem exact_component_counts_of_markers
    (hl : ∀ r ∈ seen L (A ∩ B),
       ((Finset.univ : Finset (SelectIndex M L A)).filter
        fun a => marker M L A B a = .inl r).card = 2 * regionNumber M L A B r + 1)
    (hr : ∀ r ∈ seen L (A ∩ B),
       ((Finset.univ : Finset (SelectIndex M L B)).filter
        fun b => marker M L B A b = .inl r).card = 2 * regionNumber M L A B r + 1)
    (c : PhysicalOverlap M L N sym irr A B) :
    let l := chosenOwner M L N sym irr A
    let r := chosenOwner M L N sym irr B
    let u := cell M L A x
    let v := cell M L B x
    let Q := componentCounts l r u v c
    Q.left = Q.right ∧ Q.A = 2 * seamCount M L N sym irr A B c := by
  intro l r u v Q
  change (componentCounts l r u v c).left = (componentCounts l r u v c).right ∧
    (componentCounts l r u v c).A = 2 * seamCount M L N sym irr A B c
  clear Q
  refine Quotient.inductionOn c ?_
  intro a
  let c' := overlap M L N sym irr A B a
  change (componentCounts l r u v c').left = (componentCounts l r u v c').right ∧
    (componentCounts l r u v c').A = 2 * seamCount M L N sym irr A B c'
  let markerA := markerBoth M L A B a
  have hL : lefts l r c' =
      (Finset.univ.filter fun z => marker M L A B z = markerA) := by
    ext z
    simp only [lefts,Finset.mem_filter,Finset.mem_univ,true_and]
    exact overlap_iff_marker M L N sym irr A B hconn (.inl z) a
  have hR : rights l r c' =
      (Finset.univ.filter fun z => marker M L B A z = markerA) := by
    ext z
    simp only [rights,Finset.mem_filter,Finset.mem_univ,true_and]
    exact overlap_iff_marker M L N sym irr A B hconn (.inr z) a
  have hpass : overlapComponent l r (.inl u) = c' ↔
      Sum.inl (trim (A ∩ B) x.bits) = markerA := by
    have H := overlap_iff_marker M L N sym irr A B hconn (.inl u) a
    change _ ↔ marker M L A B (cell M L A x) = markerA at H
    rw [marker_cell] at H
    exact H
  have hpass' : overlapComponent l r (.inr v) = c' ↔
      Sum.inl (trim (A ∩ B) x.bits) = markerA := by
    exact (Iff.of_eq (congrArg (fun c => c = c') (cell_anchor M L N sym irr A B x).symm)).trans hpass
  have hfree : (componentCounts l r u v c').free = true ↔
      Sum.inl (trim (A ∩ B) x.bits) = markerA := by
    rw [count_free,hpass,hpass',or_self]
  have sfilt : ((A ∆ B).filter fun i => seamComp M L N sym irr A B i = c') =
      ((A ∆ B).filter fun i => Sum.inl (seamRegion L (A ∩ B) i) = markerA) := by
    ext i
    simp only [Finset.mem_filter]
    refine and_congr_right (fun hi => ?_)
    have H : i ∉ A ∩ B := by
      rcases Finset.mem_symmDiff.mp hi with hi|hi
      · exact fun h => hi.2 (Finset.mem_inter.mp h).2
      · exact fun h => hi.2 (Finset.mem_inter.mp h).1
    have E := overlap_iff_marker M L N sym irr A B hconn (.inl (cell M L A (bridgeCopy L i false))) a
    change seamComp M L N sym irr A B i = c' ↔
      marker M L A B (cell M L A (bridgeCopy L i false)) = markerA at E
    rwa [marker_cell,seamRegion_both L _ _ H] at E
  cases hm : markerA with
  | inl region =>
    have hseen : region ∈ seen L (A ∩ B) := by
      obtain ⟨y,hy,_⟩ := marker_region_either M L N sym irr A B a hm
      exact (seen_mem L).mpr ⟨y,hy⟩
    have hsc : seamCount M L N sym irr A B c' = regionNumber M L A B region := by
      unfold seamCount regionNumber
      rw [sfilt,hm]
      congr
      funext i
      exact Sum.inl.injEq _ _
    have EL := hl region hseen
    have ER := hr region hseen
    rw [hm] at hL hR
    rw [count_left,count_right,hL,hR,EL,ER]
    constructor
    · by_cases H : Sum.inl (trim (A ∩ B) x.bits) = markerA
      · rw [if_pos (hpass.mpr H),if_pos (hpass'.mpr H)]
      · rw [if_neg (hpass.not.mpr H),if_neg (hpass'.not.mpr H)]
    · unfold ComponentCounts.A
      rw [count_left,hL,EL,hsc]
      by_cases h : Sum.inl (trim (A ∩ B) x.bits) = markerA
      · rw [if_pos (hfree.mpr h),if_pos (hpass.mpr h)]
        omega
      · rw [if_neg (hfree.not.mpr h),if_neg (hpass.not.mpr h),evenDown]
        omega
  | inr m =>
    have hsc : seamCount M L N sym irr A B c' = 0 := by
      unfold seamCount
      rw [sfilt,hm]
      have hF : ((A ∆ B).filter fun i => Sum.inl (seamRegion L (A ∩ B) i) = Sum.inr m) = ∅ := by
        ext i; simp
      simp [hF]
    obtain ⟨EL,ER⟩ := marker_isolated_single M L ⟨a,hm⟩
    rw [hm] at hL hR
    have hn : Sum.inl (trim (A ∩ B) x.bits) ≠ markerA := by rw [hm]; simp
    rw [count_left,count_right,hL,hR,EL,ER,if_neg (hpass.not.mpr hn),if_neg (hpass'.not.mpr hn),Nat.sub_zero]
    refine ⟨rfl,?_⟩
    rw [ComponentCounts.A,if_neg (hfree.not.mpr hn),count_left,hL,EL,
      if_neg (hpass.not.mpr hn),hsc]
    rfl

#print axioms exact_component_counts_of_markers
end
end TIR2.V88.Separators
