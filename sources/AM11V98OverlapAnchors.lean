import AM11V98Restricted
import CP07V96Incidence

namespace TIR2.V88.Separators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.CP07.V96
open Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)

abbrev restricted (S : Finset I) := restrictLabels M L (· ∈ S)
abbrev SelectIndex (S : Finset I) := AllIndex (restricted M L S)

def chosenOwner (S : Finset I) (p : V × Fin 4) : SelectIndex M L S :=
  (allColumn_cover (L := restricted M L S) N sym irr p.1 p.2).choose

theorem chosenOwner_iff (S : Finset I) (p : V × Fin 4) (c : SelectIndex M L S) :
    chosenOwner M L N sym irr S p = c ↔ hasPoint (allColumn N sym c p.1) p.2 = true := by
  let h := (allColumn_cover (L := restricted M L S) N sym irr p.1 p.2).choose_spec
  constructor
  · intro H
    exact H ▸ h.1
  · intro H
    exact (h.2 c H).symm

def cell (S : Finset I) (x : Copy L) : SelectIndex M L S :=
  idxOf (projectCopy M L (· ∈ S) x)

theorem cell_eq_of (S : Finset I) {x y : Copy L} (h : ∀ i ∈ S, x.bits i = y.bits i) :
    cell M L S x = cell M L S y := by
  apply congrArg Sum.inl
  apply Subtype.ext
  funext i
  exact h i i.property

def residual (S : Finset I) (i : I) (h : i ∈ S) : SelectIndex M L S :=
  .inr (.inl ⟨i,h⟩)

def localTrio (S : Finset I) (v : V) (h : ∀ i ∈ S, ¬ Endpoint M i v) :
    SelectIndex M L S := .inr (.inr ⟨v,fun i => h i i.property⟩)

theorem cell_star (S : Finset I) (x : Copy L)
    (hx : ∀ i, Endpoint M i x.orig → i ∉ S) :
    chosenOwner M L N sym irr S (x.orig,3) = cell M L S x := by
  apply (chosenOwner_iff M L N sym irr S _ _).mpr
  change hasPoint (pieceMask N _ _ x.orig) 3 = true
  rw [projected_mask_inactive M L (· ∈ S) N x hx,hasPoint_star]
  decide

theorem cell_corner_pair (S : Finset I) (x : Copy L) (i : I)
    (hi : Endpoint M i x.orig) (hS : i ∈ S) :
    ∃ j : Fin 3,
      chosenOwner M L N sym irr S (x.orig,j.castSucc) = cell M L S x ∧
      ∀ T : Finset I, i ∈ T → chosenOwner M L N sym irr T (x.orig,j.castSucc) = cell M L T x := by
  have eq := endpointCopy_unique i hi (x := x) rfl
  obtain ⟨a,b,_,_,_,ha,hb⟩ := piece_corner_pair (L := L) N sym irr i x.orig hi
  have H (j : Fin 3) (hj : pieceMask N L x.bits x.orig = corner j) :
      ∀ T : Finset I, i ∈ T →
        chosenOwner M L N sym irr T (x.orig,j.castSucc) = cell M L T x := by
    intro T ht
    apply (chosenOwner_iff M L N sym irr T _ _).mpr
    change hasPoint (pieceMask N _ _ x.orig) j.castSucc = true
    rw [projected_mask_active M L (· ∈ T) N x hi ht,hj,hasPoint_corner]
    rfl
  cases hbit : x.bits i
  · have H' := H a (by have E := eq; rw [hbit] at E; rwa [E] at ha)
    exact ⟨a,H' S hS,H'⟩
  · have H' := H b (by have E := eq; rw [hbit] at E; rwa [E] at hb)
    exact ⟨b,H' S hS,H'⟩

theorem residual_star (S : Finset I) (v : V) (i : I) (hi : Endpoint M i v) (hS : i ∈ S) :
    chosenOwner M L N sym irr S (v,3) = residual M L S i hS := by
  apply (chosenOwner_iff M L N sym irr S _ _).mpr
  change hasPoint (DMask N sym (⟨i,hS⟩ : {j // j ∈ S}) v) 3 = true
  rw [restrict_residual M (· ∈ S) N sym ⟨i,hS⟩ v,DMask_here N sym i v hi,hasPoint_dlocal]
  exact Or.inr rfl

theorem residual_corner (S : Finset I) (v : V) (i : I) (hi : Endpoint M i v) (hS : i ∈ S) :
    chosenOwner M L N sym irr S (v,(spliceIdx N sym i v hi).castSucc) =
      residual M L S i hS := by
  apply (chosenOwner_iff M L N sym irr S _ _).mpr
  change hasPoint (DMask N sym (⟨i,hS⟩ : {j // j ∈ S}) v)
       (spliceIdx N sym i v hi).castSucc = true
  rw [restrict_residual M (· ∈ S) N sym ⟨i,hS⟩ v,DMask_here N sym i v hi,hasPoint_dlocal]
  exact Or.inl rfl

theorem trio_corner (S : Finset I) (v : V) (h : ∀ i ∈ S, ¬ Endpoint M i v) (j : Fin 3) :
    chosenOwner M L N sym irr S (v,j.castSucc) = localTrio M L S v h := by
  apply (chosenOwner_iff M L N sym irr S _ _).mpr
  change hasPoint (TMask v v) j.castSucc = true
  have hh : j.val ≠ 3 := Nat.ne_of_lt j.isLt
  simp [TMask,hh]

variable (A B : Finset I)
def overlap (c : SelectIndex M L A ⊕ SelectIndex M L B) :=
  component (Sum.inl ∘ chosenOwner M L N sym irr A) (Sum.inr ∘ chosenOwner M L N sym irr B) c

theorem occ_link (p : V × Fin 4) :
    overlap M L N sym irr A B (.inl (chosenOwner M L N sym irr A p)) =
    overlap M L N sym irr A B (.inr (chosenOwner M L N sym irr B p)) := component_edge _ _ p

theorem cell_anchor (x : Copy L) :
    overlap M L N sym irr A B (.inl (cell M L A x)) =
    overlap M L N sym irr A B (.inr (cell M L B x)) := by
  by_cases ha : ∃ i ∈ A, Endpoint M i x.orig
  · obtain ⟨i,hi,he⟩ := ha
    obtain ⟨j,hj,H⟩ := cell_corner_pair M L N sym irr A x i he hi
    by_cases hB : i ∈ B
    · simpa only [hj,H B hB] using occ_link M L N sym irr A B (x.orig,j.castSucc)
    · have hnot : ∀ k ∈ B, ¬ Endpoint M k x.orig := by
        intro k hk he'
        exact hB ((M.disjoint k i _ he' he) ▸ hk)
      have OA := occ_link M L N sym irr A B (x.orig,j.castSucc)
      rw [hj,trio_corner M L N sym irr B x.orig hnot] at OA
      have OB := occ_link M L N sym irr A B (x.orig,(spliceIdx N sym i x.orig he).castSucc)
      rw [residual_corner M L N sym irr A x.orig i he hi,trio_corner M L N sym irr B x.orig hnot] at OB
      have OC := occ_link M L N sym irr A B (x.orig,3)
      rw [residual_star M L N sym irr A x.orig i he hi,
        cell_star M L N sym irr B x (fun k hk hm => hnot k hm hk)] at OC
      exact OA.trans (OB.symm.trans OC)
  · have hA : ∀ i ∈ A, ¬ Endpoint M i x.orig := fun i h he => ha ⟨i,h,he⟩
    by_cases hb : ∃ i ∈ B, Endpoint M i x.orig
    · obtain ⟨i,hi,he⟩ := hb
      obtain ⟨j,hj,_⟩ := cell_corner_pair M L N sym irr B x i he hi
      have OA := occ_link M L N sym irr A B (x.orig,j.castSucc)
      rw [hj,trio_corner M L N sym irr A x.orig hA] at OA
      have OB := occ_link M L N sym irr A B (x.orig,(spliceIdx N sym i x.orig he).castSucc)
      rw [trio_corner M L N sym irr A x.orig hA,residual_corner M L N sym irr B x.orig i he hi] at OB
      have OC := occ_link M L N sym irr A B (x.orig,3)
      rw [cell_star M L N sym irr A x (fun k hk hm => hA k hm hk),
        residual_star M L N sym irr B x.orig i he hi] at OC
      exact OC.trans (OB.symm.trans OA)
    · have OA := occ_link M L N sym irr A B (x.orig,3)
      rw [cell_star M L N sym irr A x (fun k hk hm => hA k hm hk),
        cell_star M L N sym irr B x (fun k hk hm => hb ⟨k,hm,hk⟩)] at OA
      exact OA

end
end TIR2.V88.Separators
