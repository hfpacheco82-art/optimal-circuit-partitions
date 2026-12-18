import AM11V98OverlapMarkers
import Mathlib.Data.Finset.SymmDiff

namespace TIR2.V88.Separators
open Classical
open scoped symmDiff
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)

private def sumFibre {X Y Z : Type*} (f : X ⊕ Y → Z) (z : Z) :
    {a : X ⊕ Y // f a = z} ≃ ({x : X // f (.inl x) = z} ⊕ {y : Y // f (.inr y) = z}) where
  toFun := fun ⟨a,h⟩ => match a with
    | .inl x => .inl ⟨x,h⟩
    | .inr y => .inr ⟨y,h⟩
  invFun := fun a => match a with
    | .inl x => ⟨.inl x.val,x.property⟩
    | .inr y => ⟨.inr y.val,y.property⟩
  left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
  right_inv := by rintro (⟨_,_⟩|⟨_,_⟩) <;> rfl

theorem extendedBits_injective (S : Finset I) :
    Function.Injective (liftMarker S S) := by
  intro b c h
  funext i
  have H := congrFun h i.val
  simpa [liftMarker,i.property] using H

theorem extendedBits_copy (S : Finset I) (C : Finset I) (hCS : C ⊆ S) (x : Copy L) :
    liftMarker S C (projectCopy M L (· ∈ S) x).bits = trim C x.bits := by
  funext i
  by_cases h : i ∈ S
  · simp [liftMarker,trim,projectCopy,h]
  · have hn : i ∉ C := fun hc => h (hCS hc)
    simp [liftMarker,trim,h,hn]

theorem mark_cell_count (S T : Finset I) (r : I → Bool) :
    Fintype.card {b : PieceIndex (restricted M L S) // marker M L S T (.inl b) = .inl r} =
      (slice L (S ∩ T) S r).card := by
  classical
  let C := S ∩ T
  have hCS : C ⊆ S := Finset.inter_subset_left
  have hx (b : PieceIndex (restricted M L S)) :
      ∃ x : Copy L, (projectCopy M L (· ∈ S) x).bits = b.val := by
    obtain ⟨q,hq⟩ := seenVec_exists b
    obtain ⟨x,he⟩ := projectCopy_surjective M L (· ∈ S) q
    exact ⟨x, (congrArg Copy.bits he).trans hq⟩
  let f (b : {b : PieceIndex (restricted M L S) // marker M L S T (.inl b) = .inl r}) :
      {v // v ∈ slice L C S r} :=
    ⟨liftMarker S S b.val.val,by
      obtain ⟨x,hx'⟩ := hx b.val
      have h := b.property
      change Sum.inl (liftMarker S C b.val.val) = Sum.inl r at h
      rw [← hx',extendedBits_copy M L S S (fun _ z => z) x]
      apply Finset.mem_filter.mpr
      refine ⟨(seen_mem L).mpr ⟨x,rfl⟩,?_⟩
      rw [trim_of_subset hCS,← extendedBits_copy M L S C hCS x,hx']
      exact Sum.inl.inj h⟩
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Subtype.ext (extendedBits_injective S (congrArg Subtype.val h)))
  have hs : Function.Surjective f := by
    rintro ⟨q,hq⟩
    obtain ⟨hsee,hC⟩ := Finset.mem_filter.mp hq
    obtain ⟨x,hxq⟩ := (seen_mem L).mp hsee
    let x' := projectCopy M L (· ∈ S) x
    have hm : x'.bits ∈ seen (restricted M L S) Finset.univ := (seen_mem _).mpr ⟨x',by
      funext i; simp [trim]⟩
    let b : PieceIndex (restricted M L S) := ⟨x'.bits,hm⟩
    have hh : marker M L S T (.inl b) = .inl r := by
      change Sum.inl (liftMarker S C x'.bits) = Sum.inl r
      rw [extendedBits_copy M L S C hCS x,← trim_of_subset hCS x.bits,hxq,hC]
    refine ⟨⟨b,hh⟩,Subtype.ext ?_⟩
    exact (extendedBits_copy M L S S (fun _ z => z) x).trans hxq
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

def exclusiveRegion (S T : Finset I) (r : I → Bool) : Finset I :=
  (S \ T).filter (fun i => seamRegion L (S ∩ T) i = r)

theorem mark_residual_count (S T : Finset I) (r : I → Bool) :
    Fintype.card {i : {i // i ∈ S} // marker M L S T (.inr (.inl i)) = .inl r} =
      (exclusiveRegion M L S T r).card := by
  classical
  have H (i : {i // i ∈ S}) :
      marker M L S T (.inr (.inl i)) = .inl r ↔ i.val ∈ exclusiveRegion M L S T r := by
    by_cases h : i.val ∈ T <;> simp [marker,h,exclusiveRegion,i.property]
  let e : {i : {i // i ∈ S} // marker M L S T (.inr (.inl i)) = .inl r} ≃
      {i // i ∈ exclusiveRegion M L S T r} :=
    ⟨fun i => ⟨i.val.val,(H _).mp i.property⟩,
      fun i => ⟨⟨i.val,(Finset.mem_sdiff.mp (Finset.mem_filter.mp i.property).1).1⟩,(H _).mpr i.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem mark_trio_count (S T : Finset I) (r : I → Bool) :
    Fintype.card {v : TrioIndex (restrictSpec M (· ∈ S)) //
      marker M L S T (.inr (.inr v)) = .inl r} =
      2 * (exclusiveRegion M L T S r).card := by
  classical
  let W := {i // i ∈ exclusiveRegion M L T S r}
  let Z := {v : TrioIndex (restrictSpec M (· ∈ S)) // marker M L S T (.inr (.inr v)) = .inl r}
  let vertex (i : I) (b : Bool) : V := if b then M.right i else M.left i
  have ep (i : I) (b : Bool) : Endpoint M i (vertex i b) := by cases b <;> simp [vertex,Endpoint]
  have hiS (i : W) : i.val ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp i.property).1).2
  have hiT (i : W) : i.val ∈ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp i.property).1).1
  have Hi (i : W) : seamRegion L (S ∩ T) i.val = r := by
    have H := (Finset.mem_filter.mp i.property).2
    simpa [Finset.inter_comm] using H
  have noS (i : W) (b : Bool) : ∀ j ∈ S, ¬ Endpoint M j (vertex i.val b) :=
    fun j hj h => hiS i ((M.disjoint j _ _ h (ep _ _)) ▸ hj)
  let f : W × Bool → Z := fun x =>
    ⟨⟨vertex x.1.val x.2,fun j => noS x.1 x.2 j.val j.property⟩,by
      change marker M L S T (localTrio M L S (vertex x.1.val x.2) (noS x.1 x.2)) = .inl r
      rw [marker_trio_exclusive M L S T _ (noS _ _) _ (hiT _) (ep _ _),Hi]⟩
  have hinj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have hv : vertex i.val b = vertex j.val c := congrArg (fun z : Z => z.val.val) h
    have hI : i = j := Subtype.ext (M.disjoint _ _ _ (ep _ _) (hv.symm ▸ ep _ _))
    subst j
    have hbc : b = c := by cases b <;> cases c <;> simp [vertex,M.distinct,Ne.symm (M.distinct _)] at hv ⊢
    exact Prod.ext rfl hbc
  have hsurj : Function.Surjective f := by
    intro z
    have hT : ∃ i ∈ T, Endpoint M i z.val.val := by
      by_contra hno
      have hn : ∀ i ∈ T, ¬ Endpoint M i z.val.val := fun i hi h => hno ⟨i,hi,h⟩
      have hNot : ∀ i ∈ S, ¬ Endpoint M i z.val.val := fun i hi => z.val.property ⟨i,hi⟩
      have hh := z.property
      change marker M L S T (localTrio M L S z.val.val hNot) = .inl r at hh
      rw [marker_trio_common M L S T _ hNot hn] at hh
      contradiction
    obtain ⟨i,hi,he⟩ := hT
    have hNot : ∀ i ∈ S, ¬ Endpoint M i z.val.val := fun i hi => z.val.property ⟨i,hi⟩
    have hS : i ∉ S := fun hi => hNot i hi he
    have hh := z.property
    change marker M L S T (localTrio M L S z.val.val hNot) = .inl r at hh
    rw [marker_trio_exclusive M L S T _ hNot i hi he] at hh
    have hr := Sum.inl.inj hh
    let w : W := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hS⟩,by
      simpa [Finset.inter_comm] using hr⟩⟩
    rcases he with he|he
    · exact ⟨(w,false),Subtype.ext (Subtype.ext he.symm)⟩
    · exact ⟨(w,true),Subtype.ext (Subtype.ext he.symm)⟩
  simpa only [Z,W,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.mul_comm] using
    (Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)).symm

theorem marker_region_card {A : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L A) x y)
    (S T : Finset I) {r : I → Bool} (hr : r ∈ seen L (S ∩ T)) :
    Fintype.card {j : SelectIndex M L S // marker M L S T j = .inl r} =
      2 * ((S ∆ T).filter (fun i => seamRegion L (S ∩ T) i = r)).card + 1 := by
  classical
  let C := S ∩ T
  have hS : C ∪ (S \ T) = S := by ext i; simp [C]; tauto
  have hD : Disjoint C (S \ T) := Finset.disjoint_left.mpr (by simp [C]; tauto)
  have HC := regional_cell_count L hconn C (S \ T) hD hr
  rw [hS] at HC
  have H1 := Fintype.card_congr (sumFibre (marker M L S T) (.inl r))
  have H2 := Fintype.card_congr (sumFibre (fun x => marker M L S T (.inr x)) (.inl r))
  rw [Fintype.card_sum,H2,Fintype.card_sum,mark_cell_count,mark_residual_count,mark_trio_count] at H1
  have HD : Disjoint (exclusiveRegion M L S T r) (exclusiveRegion M L T S r) := by
    apply Finset.disjoint_left.mpr
    simp [exclusiveRegion]
    tauto
  have HE : (S ∆ T).filter (fun i => seamRegion L (S ∩ T) i = r) =
      exclusiveRegion M L S T r ∪ exclusiveRegion M L T S r := by
    ext i
    simp [exclusiveRegion,Finset.mem_symmDiff,Finset.inter_comm T S]
    tauto
  rw [HE,Finset.card_union_of_disjoint HD]
  change (slice L (S ∩ T) S r).card = 1 + (exclusiveRegion M L S T r).card at HC
  rw [H1,HC]
  omega

#print axioms marker_region_card
end
end TIR2.V88.Separators
