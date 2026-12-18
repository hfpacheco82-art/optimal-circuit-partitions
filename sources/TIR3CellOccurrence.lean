import TIR3NumberingRoundtrip

open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V80 TIR2.V88.Separators TIR2.AM13.Tree TIR3.NumberingRoundtrip

namespace TIR3.CellOccurrence
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)
variable {M : SplitSpec (I := I) (Adjacent G)} (B : SideLabels M)
local notation "N" => fromLabelling L

theorem piece_star_at (x : Copy B) (h : ∀ i, ¬ Endpoint M i x.orig) :
    pieceMask N B x.bits x.orig = starMask := by
  have H := defaultCopy_unique x.orig h x rfl
  have E := piece_star (L := B) N x.orig h
  change pieceMask N B (defaultCopy B x.orig).bits (defaultCopy B x.orig).orig = starMask at E
  rw [H] at E
  exact E

/-- At a selected endpoint a cell occurrence is the corner omitting the
other exterior incidence, with the pair edge and its own side active. -/
theorem piece_corner_at (x : Copy B) (i : I) (hi : Endpoint M i x.orig) :
    ∃ p a b : Fin 3, p ≠ a ∧ p ≠ b ∧ a ≠ b ∧
      (∀ j, colAt N x j ↔ j = p ∨ j = a) ∧
      Endpoint M i ((fromLabelling L).nbr x.orig p) ∧
      ¬ Endpoint M i ((fromLabelling L).nbr x.orig a) ∧ ¬ Endpoint M i ((fromLabelling L).nbr x.orig b) ∧
      pieceMask N B x.bits x.orig = corner b := by
  classical
  obtain ⟨p,a,b,hpa,hpb,hab,hcol,hp,ha,hb⟩ :=
    colAt_endpoint N (netIrr (G := G)) (netSym (G := G)) x i hi
  refine ⟨p,a,b,hpa,hpb,hab,hcol,hp,ha,hb,?_⟩
  have eq (j : Fin 3) : decide (colAt N x j) = decide (j = p ∨ j = a) := by simp [hcol]
  rw [pieceMask_present N x.bits x rfl,eq,eq,eq,build_corner p a b hpa hpb hab]

theorem copy_occurrence (x : Copy B) :
    ∃! k : Fin 4, hasPoint (pieceMask N B x.bits x.orig) k = true := by
  classical
  by_cases h : ∃ i, Endpoint M i x.orig
  · obtain ⟨i,hi⟩ := h
    obtain ⟨p,a,b,_,_,_,_,_,_,_,he⟩ := piece_corner_at L B x i hi
    refine ⟨b.castSucc, by simp [he],?_⟩
    intro k hk
    have H := (hasPoint_corner b k).mp (he ▸ hk)
    exact Fin.ext H
  · push_neg at h
    have he := piece_star_at L B x h
    refine ⟨3,by rw [he]; exact (hasPoint_star 3).mpr rfl,?_⟩
    intro k hk
    exact Fin.ext ((hasPoint_star k).mp (he ▸ hk))

noncomputable def copySlot (x : Copy B) : Fin 4 := (copy_occurrence L B x).exists.choose

theorem copySlot_iff (x : Copy B) (k : Fin 4) :
    hasPoint (pieceMask N B x.bits x.orig) k = true ↔ k = copySlot L B x := by
  have H := (copy_occurrence L B x).exists.choose_spec
  obtain ⟨y,hy,unique⟩ := copy_occurrence L B x
  exact ⟨fun h => (unique k h).trans (unique _ H).symm,fun he => he.symm ▸ H⟩

end TIR3.CellOccurrence

#print axioms TIR3.CellOccurrence.piece_corner_at
#print axioms TIR3.CellOccurrence.copySlot_iff
