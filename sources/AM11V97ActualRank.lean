import AM11V97Lift
import AM11V97Spectrum

open scoped BigOperators
open TIR2.V88.Separators TIR2.AM11.V97 TIR2.CP07.V96

namespace CP07V97.AM11
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I]
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} (L : SideLabels M)
variable (N : Numbering (adj := adj))

local instance : Fintype (Retained M) := Fintype.ofFinite _

/-- Turn the *physical* v88 occurrence spectrum into an optimal integer
lifting alphabet. The incidence completeness is discharged by the graph
and its opening; it is not an extra hypothesis. This is a local alphabet:
global signed-read realizability still has its original v96 hypothesis. -/
theorem actual_split_minRank {S K : Type*} [Fintype S] [Fintype K]
    (sym : Symmetric adj) (irr : Irreflexive adj) (cub : Cubic adj) (bc : Biconn adj)
    {s t : V} (hs : adj s t) (hopen : ∀ i, ¬ Ends (M := M) s t i)
    (B : S → K → Bit) (cap : (binaryRowRank B + 1)/2 ≤ 2*Fintype.card I) :
    ∃ (q : Right L),
      let e := openedLabels L sym irr cub bc hs hopen q
      let l := e ∘ lft L
      let r := e ∘ rgt L N sym irr
      let A : S → Marginal K → Prop :=
        occurrenceLift (Fintype.card I) (E := fun _ => Retained M) (fun _ => l) (fun _ => r) B
      minRank A = binaryRowRank B ∧ ∃ d, Lift A d := by
  obtain ⟨_,_,q,_,_,_,_,H⟩ := physical_split_spectrum L N sym irr cub bc hs hopen
  refine ⟨q,?_⟩
  dsimp only at H ⊢
  exact occurrenceLift_minRank_with_capacity (E := fun _ => Retained M) _ _ _
    (fun _ d h₁ h₂ => (H.1 d).mpr ⟨h₁,h₂⟩) B cap

end
end CP07V97.AM11

#print axioms CP07V97.AM11.actual_split_minRank
