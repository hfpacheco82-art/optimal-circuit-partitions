import AM13PrescribedOptima

open TIR2.V57.Geometry TIR2.V88.Separators TIR2.V80 TIR2.M08.V88 TIR2.CP07.V99.AM11
open TIR2.V87.AM13 TIR2.Amigo05.V70 TIR2.AM11.V97 TIR2.V87.NetworkOpening CP07V97.AM11
open scoped BigOperators symmDiff
open Classical

namespace TIR2.AM13.Tree
noncomputable section

/-- All positive even radii are attained by two actual optimal physical
partitions of the stated order, with the whole interval of differences.
One optimum is the true canonical partition. -/
theorem all_even_optimal (m : ℕ) (hm : 0 < m) :
    let T := pathGraph m
    let pos := path_pos m hm
    let l := firstPathLeaf m hm
    let R := assemblyGraph T pos
    let G := graphNetwork R (assembly_cubic T pos)
    let s : PV T := .inr (l,1)
    let t : PV T := .inr (l,2)
    let q : R.edgeSet := ⟨s(s,t),(SimpleGraph.mem_edgeSet R).mpr (assembly_opening T pos l)⟩
    Fintype.card (PV T) = 2*m+8 ∧
    ∃ (L : Labelling G) (P Q : CP07V98.Partition (PV T × Fin 4)),
      IsOpenOptimum L q s t P ∧ IsOpenOptimum L q s t Q ∧
      P.closed = Finset.univ.image (fun v : PV T => points (TMask v)) ∧
      CP07V98.radius P Q = (2 * m : ℝ) ∧
      (∀ z : ℤ, (∃ H : Finset (PV T × Fin 4), P.count H - Q.count H = (z : ℝ)) ↔
        -(2 * (m : ℤ)) ≤ z ∧ z ≤ 2 * (m : ℤ)) := by
  intro T pos l R G s t q
  have hpos : 0 < Fintype.card (pathGraph m).edgeSet := by
    rw [path_card_edges]
    exact hm
  have h := prescribed_tree_optima (pathGraph m) (path_isTree m) hpos pos l
  dsimp only at h
  simpa only [path_card_edges, path_card_leaves m hm, show 4 * (2 : ℕ) = 8 by decide] using h

#print axioms all_even_optimal
end
end TIR2.AM13.Tree
