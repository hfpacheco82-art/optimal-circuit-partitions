import M08V88BuildRead

namespace TIR2.V88.Separators
open TIR2.V57.Geometry TIR2.Amigo05.V70
open Classical
noncomputable section

variable {V I : Type*} {adj : V → V → Prop}
variable (M : SplitSpec (I := I) adj) (L : SideLabels M) (P : I → Prop)
variable (N : Numbering (adj := adj))

def restrictSpec : SplitSpec (I := {i // P i}) adj :=
  { left := fun i => M.left i
    right := fun i => M.right i
    distinct := fun i => M.distinct i
    edge := fun i => M.edge i
    disjoint := fun _ _ _ a b => Subtype.ext (M.disjoint _ _ _ a b) }

theorem endpoint_restrict (i : {i // P i}) (v : V) :
    Endpoint (restrictSpec M P) i v ↔ Endpoint M i v := Iff.rfl

def restrictLabels : SideLabels (restrictSpec M P) :=
  { side := fun i => L.side i
    same := fun i => L.same i
    port := fun i => L.port i }

def projectCopy (x : Copy L) : Copy (restrictLabels M L P) :=
  ⟨x.orig,fun i => x.bits i, fun i h => x.fixed i h⟩

theorem projectCopy_surjective : Function.Surjective (projectCopy M L P) := by
  intro x
  let b : I → Bool := fun i => if h : P i then x.bits ⟨i,h⟩ else L.side i x.orig
  let y : Copy L := ⟨x.orig,b,by
    intro i hi
    by_cases h : P i
    · simpa [b,h] using x.fixed ⟨i,h⟩ hi
    · simp [b,h]⟩
  refine ⟨y,Copy.ext' _ rfl ?_⟩
  funext i
  simp [projectCopy,y,b,i.property]

theorem projected_col_active (x : Copy L) {i : I} (hx : Endpoint M i x.orig)
    (hi : P i) (j : Fin 3) :
    colAt N (projectCopy M L P x) j ↔ colAt N x j := by
  let i' : {i // P i} := ⟨i,hi⟩
  change colAt N (projectCopy M L P x) j ↔ goodAt L x (N.nbr x.orig j)
  rw [goodAt_endpoint L x i hx (adjPort N _ _)]
  have H := goodAt_endpoint (restrictLabels M L P) (projectCopy M L P x) i' hx (adjPort N _ j)
  exact H

theorem projected_col_inactive (x : Copy L)
    (hx : ∀ i, Endpoint M i x.orig → ¬ P i) (j : Fin 3) :
    colAt N (projectCopy M L P x) j := by
  apply colAt_unselected N
  intro i hi
  exact hx i hi i.property

theorem projected_mask_active (x : Copy L) {i : I} (hx : Endpoint M i x.orig)
    (hi : P i) :
    pieceMask N (restrictLabels M L P) (projectCopy M L P x).bits x.orig =
      pieceMask N L x.bits x.orig := by
  change pieceMask N _ _ (projectCopy M L P x).orig = _
  rw [pieceMask_present N _ (projectCopy M L P x) rfl, pieceMask_present N _ x rfl]
  simp only [projected_col_active M L P N x hx hi]

theorem projected_mask_inactive (x : Copy L)
    (hx : ∀ i, Endpoint M i x.orig → ¬ P i) :
    pieceMask N (restrictLabels M L P) (projectCopy M L P x).bits x.orig = starMask := by
  change pieceMask N _ _ (projectCopy M L P x).orig = _
  rw [pieceMask_present N _ (projectCopy M L P x) rfl]
  simp only [projected_col_inactive M L P N x hx, decide_true]
  rfl

variable (sym : Symmetric adj) (irr : Irreflexive adj)

theorem restrict_residual (i : {i // P i}) (v : V) :
    DMask (M:=restrictSpec M P) N sym i v = DMask (M:=M) N sym i v := by
  by_cases hv : Endpoint M i v
  · rw [DMask_here N sym i v ((endpoint_restrict M P i v).mpr hv),
      DMask_here N sym i.val v hv]
    congr 1
  · rw [DMask_off N sym i v ((endpoint_restrict M P i v).not.mpr hv),
      DMask_off N sym i.val v hv]

#print axioms projected_mask_active
#print axioms projected_mask_inactive
#print axioms restrict_residual
end
end TIR2.V88.Separators
