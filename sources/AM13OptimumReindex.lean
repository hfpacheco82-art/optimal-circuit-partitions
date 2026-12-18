import AM13ObservationReindex
import AM13SelectedFamily

open scoped BigOperators
open TIR2.V57.Geometry TIR2.V88.Separators TIR2.V80 TIR2.M08.V88 TIR2.CP07.V99.AM11
open TIR2.V87.AM13 TIR2.Amigo05.V70

namespace TIR2.AM13.Tree
noncomputable section
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E}

theorem reindex_open_optimum
    (L L' : Labelling G) (q : E) (s t : V) (P : CP07V98.Partition (V × Fin 4))
    (h : IsOpenOptimum L q s t P) :
    IsOpenOptimum L' q s t (P.reindex (pointPerm L L')) := by
  obtain ⟨z,hz,hcard,hLeft,hRight,hzshape,hmax⟩ := h
  let e := pointPerm L L'
  let k := qcolsEquiv L L' q
  let z' := z ∘ k.symm
  refine ⟨z',reindexLP_graph L L' q z hz,(reindex_objective L L' q z).trans hcard,
    (reindex_terminalMass L L' q s z).trans hLeft,
    (reindex_terminalMass L L' q t z).trans hRight,?_,?_⟩
  · intro c'
    obtain ⟨c,rfl⟩ := k.surjective c'
    change z (k.symm (k c)) = _
    rw [k.symm_apply_apply,hzshape]
    apply if_congr _ rfl rfl
    change c.val = P.passage ∨ c.val ∈ P.closed ↔
      e.finsetCongr c.val = (P.reindex e).passage ∨ e.finsetCongr c.val ∈ (P.reindex e).closed
    rw [P.reindex_passage e, P.reindex_closed_iff e c.val, e.finsetCongr.injective.eq_iff]
  · intro y hy hyL hyR
    let y' := y ∘ (qcolsEquiv L' L q).symm
    have H := hmax y' (reindexLP_graph L' L q y hy)
      ((reindex_terminalMass L' L q s y).trans hyL) ((reindex_terminalMass L' L q t y).trans hyR)
    exact (reindex_objective L' L q y).ge.trans (H.trans (reindex_objective L L' q z).ge)

theorem reindex_observation_spectrum (L L' : Labelling G) (P Q : CP07V98.Partition (V × Fin 4)) (d : ℝ) :
    (∃ H, (P.reindex (pointPerm L L')).count H - (Q.reindex (pointPerm L L')).count H = d) ↔
      (∃ H, P.count H - Q.count H = d) := by
  let e := pointPerm L L'
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨K,rfl⟩ := e.finsetCongr.surjective H
    change (P.reindex e).count (e.finsetCongr K) - (Q.reindex e).count (e.finsetCongr K) = d at h
    rw [P.reindex_count e K,Q.reindex_count e K] at h
    exact ⟨K,h⟩
  · rintro ⟨H,h⟩
    refine ⟨e.finsetCongr H,?_⟩
    change (P.reindex e).count (e.finsetCongr H) - (Q.reindex e).count (e.finsetCongr H) = d
    rwa [P.reindex_count e H,Q.reindex_count e H]

#print axioms reindex_open_optimum
#print axioms reindex_observation_spectrum

end
end TIR2.AM13.Tree
