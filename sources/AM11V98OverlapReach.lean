import AM11V98OverlapAnchors
import AM11V98RegionCount

namespace TIR2.V88.Separators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.CP07.V96
open Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)
variable (A B : Finset I)

theorem overlap_mixed_reach {O : V → V → Prop} {x y : Copy L}
    (h : Relation.ReflTransGen (mixed L O (fun i => i ∉ A ∩ B)) x y) :
    overlap M L N sym irr A B (.inl (cell M L A x)) =
    overlap M L N sym irr A B (.inl (cell M L A y)) := by
  induction h with
  | refl => rfl
  | @tail x' y' _ he ih =>
    refine ih.trans ?_
    obtain h|⟨i,hi,ha⟩ := he
    · congr 2
      exact cell_eq_of M L A (fun j _ => congrFun h.1.2 j)
    · by_cases hiA : i ∈ A
      · have hiB : i ∉ B := fun h => hi (Finset.mem_inter.mpr ⟨hiA,h⟩)
        rw [cell_anchor M L N sym irr A B x',cell_anchor M L N sym irr A B y']
        congr 2
        exact cell_eq_of M L B (fun j hj => aux_other_bits L (i := i) (j := j) (fun h => hiB (h ▸ hj)) ha)
      · congr 2
        exact cell_eq_of M L A (fun j hj => aux_other_bits L (i := i) (j := j) (fun h => hiA (h ▸ hj)) ha)

/-- Two actual A/B cell pieces in the same common-split region belong
to the same component of the physical overlap, not merely the same cell
of an abstract incidence model. -/
theorem overlap_same_region {O : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L O) x y)
    {x y : Copy L} (h : trim (A ∩ B) x.bits = trim (A ∩ B) y.bits) :
    overlap M L N sym irr A B (.inl (cell M L A x)) =
    overlap M L N sym irr A B (.inr (cell M L B y)) :=
  (overlap_mixed_reach M L N sym irr A B
    (mixed_reach_of_mask L (A ∩ B) (trim_eq_iff.mp h) (hconn x y))).trans
      (cell_anchor M L N sym irr A B y)

theorem exclusive_aux_anchor (i : I) (hi : i ∈ A) (hn : i ∉ B) :
    overlap M L N sym irr A B (.inl (residual M L A i hi)) =
    overlap M L N sym irr A B (.inl (cell M L A (bridgeCopy L i false))) := by
  let x := bridgeCopy L i false
  have he : Endpoint M i x.orig := Or.inl rfl
  have ho : ∀ j, Endpoint M j x.orig → j ∉ B := by
    intro j h hj
    exact hn ((M.disjoint j i _ h he) ▸ hj)
  have H := occ_link M L N sym irr A B (x.orig,3)
  rw [residual_star M L N sym irr A x.orig i he hi,
      cell_star M L N sym irr B x ho] at H
  exact H.trans (cell_anchor M L N sym irr A B x).symm

theorem exclusive_aux_trio_anchor (i : I) (hi : i ∈ A) (hn : i ∉ B)
    (x : Copy L) (hx : Endpoint M i x.orig) :
    ∃ h : ∀ j ∈ B, ¬ Endpoint M j x.orig,
      overlap M L N sym irr A B (.inr (localTrio M L B x.orig h)) =
      overlap M L N sym irr A B (.inl (cell M L A x)) := by
  have H : ∀ j ∈ B, ¬ Endpoint M j x.orig := by
    intro j hj he
    exact hn ((M.disjoint j i _ he hx) ▸ hj)
  obtain ⟨j,hj,_⟩ := cell_corner_pair M L N sym irr A x i hx hi
  refine ⟨H,?_⟩
  have E := occ_link M L N sym irr A B (x.orig,j.castSucc)
  rw [hj,trio_corner M L N sym irr B x.orig H] at E
  exact E.symm

#print axioms overlap_same_region
#print axioms exclusive_aux_anchor
#print axioms exclusive_aux_trio_anchor
end
end TIR2.V88.Separators
