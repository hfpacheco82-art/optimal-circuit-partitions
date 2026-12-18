import TIR3RegionIdentify

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.ActivePhysicalGraph TIR3.ActiveSides
open TIR3.RegionConnectivity TIR3.CellSelection TIR3.RegionReadout

namespace TIR3.ExteriorRead
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false

theorem unique_read (x : Copy S) (v : V) (j : Fin 3)
    (uv : x.orig ≠ v) (he : G.ends (L.port x.orig j) = {x.orig,v})
    (uniq : ∀ a b : Copy S, a.orig = x.orig → b.orig = v → a.bits = b.bits → a.bits = x.bits)
    (compatible : ∀ i, ¬ Endpoint M i v → x.bits i = S.side i v)
    (R : Cells S → Prop) :
    regionFlag M S L R x.orig j ↔ R (cell M S x) := by
  let y := copyAt S v x.bits compatible
  constructor
  · rintro ⟨a,b,ha,ub,eb,eq,hR⟩
    have bv : b.orig = v := by
      have h : b.orig ∈ G.ends (L.port x.orig j) := by rw [eb]; simp
      rw [he] at h
      exact (show b.orig = x.orig ∨ b.orig = v by simpa using h).resolve_left ub.symm
    exact (Subtype.ext (uniq a b ha bv eq) : cell M S a = cell M S x) ▸ hR
  · intro h
    exact ⟨x,y,rfl,uv,he,rfl,h⟩

theorem unsplit (x : Copy S) (v : V) (j : Fin 3)
    (uv : x.orig ≠ v) (he : G.ends (L.port x.orig j) = {x.orig,v})
    (unmatched : ∀ i, ¬ Endpoint M i x.orig) (R : Cells S → Prop) :
    regionFlag M S L R x.orig j ↔ R (cell M S x) := by
  apply unique_read M S L x v j uv he
  · intro a _ ha _ _
    funext j
    exact (a.fixed j (ha.symm ▸ unmatched j)).trans (ha.symm ▸ (x.fixed j (unmatched j)).symm)
  · intro j hj
    exact (x.fixed j (unmatched j)).trans (S.same j _ _ (unmatched j) hj ⟨uv,_,he⟩)

theorem split (x : Copy S) (v : V) (j : Fin 3) (i : J)
    (uv : x.orig ≠ v) (he : G.ends (L.port x.orig j) = {x.orig,v})
    (hi : Endpoint M i x.orig) (hv : ¬ Endpoint M i v) (sv : S.side i v = x.bits i)
    (R : Cells S → Prop) :
    regionFlag M S L R x.orig j ↔ R (cell M S x) := by
  classical
  apply unique_read M S L x v j uv he
  · intro a b ha hb eq
    funext j
    by_cases ji : j = i
    · subst j
      exact (congrFun eq i).trans ((b.fixed i (hb.symm ▸ hv)).trans (hb.symm ▸ sv))
    · have U : ¬ Endpoint M j x.orig := fun hj => ji (M.disjoint j i _ hj hi)
      exact (a.fixed j (ha.symm ▸ U)).trans (ha.symm ▸ (x.fixed j U).symm)
  · intro j hj
    by_cases ji : j = i
    · subst j; exact sv.symm
    · have U : ¬ Endpoint M j x.orig := fun H => ji (M.disjoint j i _ H hi)
      exact (x.fixed j U).trans (S.same j _ _ U hj ⟨uv,_,he⟩)

end TIR3.ExteriorRead
#print axioms TIR3.ExteriorRead.unsplit
#print axioms TIR3.ExteriorRead.split
