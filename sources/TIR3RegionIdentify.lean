import TIR3RegionReadout

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.ActivePhysicalGraph TIR3.ActiveSides
open TIR3.RegionConnectivity TIR3.CellSelection TIR3.RegionReadout

namespace TIR3.RegionIdentify
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false

theorem flag_mask (R : Cells S → Prop) (u : V) (j : Fin 3) :
    flagAt (regionMask M S L R u) j = true ↔ regionFlag M S L R u j := by
  classical
  unfold regionMask
  fin_cases j <;> simp [flagAt,buildFlags]

/-- Every cell has a literal incidence that occurs in that cell and no
other cell. At a paired vertex use its exterior incidence on that side. -/
theorem private_incidence (cub : Cubic (Adjacent G)) (x : Copy S) :
    ∃ j : Fin 3, ∀ R : Cells S → Prop,
      regionFlag M S L R x.orig j ↔ R (cell M S x) := by
  classical
  let u := x.orig
  have P (v : V) (hv : Adjacent G u v) (g : E) (he : G.ends g = {u,v})
      (uniq : ∀ a b : Copy S, a.orig = u → b.orig = v → a.bits = b.bits → a.bits = x.bits)
      (compatible : ∀ i, ¬ Endpoint M i v → x.bits i = S.side i v) :
      ∃ j : Fin 3, ∀ R : Cells S → Prop, regionFlag M S L R x.orig j ↔ R (cell M S x) := by
    have hu : u ∈ G.ends g := by rw [he]; simp
    obtain ⟨j,hj⟩ := port_onto L u g ((mem_ports G u g).mpr hu)
    let y := copyAt S v x.bits compatible
    refine ⟨j,fun R => ⟨?_,?_⟩⟩
    · rintro ⟨a,b,ha,ub,eb,eq,hR⟩
      change a.orig = u at ha
      change G.ends (L.port u j) = {u,b.orig} at eb
      rw [hj] at eb
      have bv : b.orig = v := by
        have h : b.orig ∈ G.ends g := by rw [eb]; simp
        rw [he] at h
        have J : b.orig = u ∨ b.orig = v := by simpa using h
        exact J.resolve_left ub.symm
      have C : cell M S a = cell M S x := Subtype.ext (uniq a b ha bv eq)
      exact C ▸ hR
    · intro h
      refine ⟨x,y,rfl,hv.1,?_,rfl,h⟩
      change G.ends (L.port u j) = {u,v}
      exact hj.symm ▸ he
  by_cases h : ∃ i, Endpoint M i u
  · obtain ⟨i,hi⟩ := h
    obtain ⟨v,⟨vn,uv,sv⟩,_⟩ := S.port i u hi (x.bits i)
    obtain ⟨uvne,g,he⟩ := uv
    have uv : Adjacent G u v := ⟨uvne,g,he⟩
    apply P v uv g he
    · intro a b ha hb eq
      funext j
      by_cases ji : j = i
      · subst j
        have V : ¬ Endpoint M i b.orig := hb.symm ▸ vn
        exact (congrFun eq i).trans ((b.fixed i V).trans (hb.symm ▸ sv))
      · have U : ¬ Endpoint M j u := fun hj => ji (M.disjoint j i u hj hi)
        exact (a.fixed j (ha.symm ▸ U)).trans (ha.symm ▸ (x.fixed j U).symm)
    · intro j hj
      by_cases ji : j = i
      · subst j; exact sv.symm
      · have U : ¬ Endpoint M j u := fun H => ji (M.disjoint j i u H hi)
        exact (x.fixed j U).trans (S.same j u v U hj uv)
  · obtain ⟨v,a,b,_,_,_,H⟩ := cub u
    have uv := (H v).mpr (.inl rfl)
    obtain ⟨uvne,g,he⟩ := uv
    have uv : Adjacent G u v := ⟨uvne,g,he⟩
    have f (i : J) : ¬ Endpoint M i u := fun hi => h ⟨i,hi⟩
    apply P v uv g he
    · intro a _ ha _ _
      funext j
      exact (a.fixed j (ha.symm ▸ f j)).trans (ha.symm ▸ (x.fixed j (f j)).symm)
    · exact fun j hj => (x.fixed j (f j)).trans (S.same j u v (f j) hj uv)

theorem regionMask_injective (cub : Cubic (Adjacent G)) :
    Function.Injective (regionMask M S L) := by
  classical
  intro R T eq
  funext c
  apply propext
  obtain ⟨x,hx,cx⟩ := Finset.mem_image.mp c.property
  have ec : cell M S x = c := Subtype.ext cx
  obtain ⟨j,H⟩ := private_incidence M S L cub x
  rw [← ec,← H R,← H T,← flag_mask M S L R,← flag_mask M S L T,eq]

theorem regionPoints_injective (cub : Cubic (Adjacent G)) :
    Function.Injective (fun R : Cells S → Prop => toPointSet (regionMask M S L R)) := by
  intro R T eq
  apply regionMask_injective M S L cub
  exact pointSetEquiv.injective eq

end TIR3.RegionIdentify
#print axioms TIR3.RegionIdentify.regionPoints_injective
