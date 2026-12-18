import TIR3RegionRestrictionQ

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators TIR3.MixtureAlgebra TIR3.MixtureTransfer TIR3.BalancedHull
open TIR3.RegionConnectivity TIR3.RegionReadout TIR3.RegionRestriction TIR3.RegionBoundary
open TIR3.TreeConvexCover TIR3.TreePartitionExtract TIR3.PartitionCut TIR3.TreeRegionGeometry
open TIR3.RegionFamily TIR3.RegionProjection TIR3.IncidenceReduced TIR3.RegionRestrictionQ

namespace TIR3.RegionAffine
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i)

abbrev B := {z | BalancedOpt L q s t z}

abbrev Remaining (c : LCols (openSig L q)) :=
  (∃ a, c.val = TIR3.NonunitaryMasks.residual M L a) ∨ ∃ v, c.val = toPointSet (singleTrio v)

abbrev Selected (c : LCols (openSig L q)) :=
  (∃ r, col M S L st hq bc ho r = c) ∨ Remaining M L c

include complete in
theorem support_of_balanced (z : LCols (openSig L q) → ℝ) (hz : BalancedOpt L q s t z)
    (c : LCols (openSig L q)) (hp : z c ≠ 0) : Selected M S L st hq bc ho c := by
  classical
  have pos := lt_of_le_of_ne (hz.1.1 c) hp.symm
  obtain ⟨P,good,_,rest⟩ := physical_native M S L st hq bc complete ho z hz
  let i : {c // 0 < z c} := ⟨c,pos⟩
  have HH := good i
  rcases HH with ⟨_,⟨v,hv⟩,_,_⟩|⟨nu,_⟩
  · have Z := (read_region M S L st hq bc ho c _ (good i) v).mp hv
    exact .inl (Z.imp fun _ h => h.1)
  · apply Or.inr
    exact rest i
      (fun h => by
        obtain ⟨⟨u,j⟩,hj⟩ := c.property.1
        have E : 0 < (atVertex c.val u).card :=
          Finset.card_pos.mpr ⟨(u,j),Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
        have H : (atVertex c.val u).card ≤ 1 := h u
        apply nu u
        change (atVertex c.val u).card = 1
        omega)

noncomputable def occurrence : (LCols (openSig L q) → ℝ) →ₗ[ℝ] (V × Fin 4 → ℝ) :=
  TIR3.RegionDimension.coverage (fun c p => p ∈ c.val)

theorem occurrence_balanced (z : LCols (openSig L q) → ℝ) (hz : BalancedOpt L q s t z) :
    occurrence (q := q) L z = fun _ => 1 := by
  classical
  funext p
  have H := hz.1.2.1 p
  simp only [occurrence,TIR3.RegionDimension.coverage,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← H]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hh : p ∈ c.val <;> simp [hh]

noncomputable def permitted : Submodule ℝ (LCols (openSig L q) → ℝ) :=
  LinearMap.ker (occurrence (q := q) L) ⊓ ⨅ c : {c // ¬ Selected M S L st hq bc ho c},
    LinearMap.ker (LinearMap.proj c.val)

include complete in
theorem span_permitted :
    vectorSpan ℝ (B (q := q) (s := s) (t := t) L) ≤ permitted M S L st hq bc ho := by
  classical
  let Z := B (q := q) (s := s) (t := t) L
  let p := indicator M S L q (· ∈ (∅ : Finset J))
  have hp : p ∈ Z := complete_indicator M S L ∅ st hq bc ho
  rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  change x - p ∈ permitted M S L st hq bc ho
  rw [permitted, Submodule.mem_inf,Submodule.mem_iInf]
  refine ⟨?_,fun c => ?_⟩
  · rw [LinearMap.mem_ker,map_sub,occurrence_balanced L x hx,occurrence_balanced L p hp,sub_self]
  · change x c.val - p c.val = 0
    rw [not_not.mp (mt (support_of_balanced M S L st hq bc complete ho x hx c.val) c.property),
      not_not.mp (mt (support_of_balanced M S L st hq bc complete ho p hp c.val) c.property),sub_self]

theorem permitted_zero (d : LCols (openSig L q) → ℝ)
    (hd : d ∈ permitted M S L st hq bc ho) (hz : project M S L st hq bc ho d = 0) : d = 0 := by
  classical
  rw [permitted, Submodule.mem_inf,Submodule.mem_iInf] at hd
  apply TIR3.RemainderUniqueness.unique M L Subtype.val Subtype.val_injective d 0
  · intro p
    have H := congrFun (LinearMap.mem_ker.mp hd.1) p
    simp only [occurrence,TIR3.RegionDimension.coverage,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at H
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_ite,mul_one,mul_zero,ite_self]
    refine Eq.trans ?_ H
    apply Finset.sum_congr rfl
    intro c _
    by_cases hh : p ∈ c.val <;> simp [hh]
  · intro c nc
    have hh : Selected M S L st hq bc ho c := by
      apply Classical.byContradiction
      intro cNot
      have hh := LinearMap.mem_ker.mp (hd.2 ⟨c,cNot⟩)
      change d c = 0 at hh
      exact nc hh
    rcases hh with ⟨r,rfl⟩|hh
    · exact (nc (congrFun hz r)).elim
    · exact hh

include complete in
theorem map_to_Q :
    project M S L st hq bc ho '' B (q := q) (s := s) (t := t) L = Q (cellGraph S) := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact projection_mem M S L st hq bc complete ho z hz
  · exact every_region_weight M S L st hq bc ho w

include complete in
theorem affine_span_inj :
    Set.InjOn (project M S L st hq bc ho)
      (affineSpan ℝ (B (q := q) (s := s) (t := t) L)) := by
  intro x hx y hy e
  have H := AffineSubspace.vsub_mem_direction hx hy
  rw [direction_affineSpan] at H
  apply sub_eq_zero.mp
  apply permitted_zero M S L st hq bc ho _ (span_permitted M S L st hq bc complete ho H)
  change project M S L st hq bc ho (x - y) = 0
  rw [map_sub,e,sub_self]

include st hq bc complete ho in
theorem balanced_dimension :
    Module.finrank ℝ (vectorSpan ℝ (B (q := q) (s := s) (t := t) L)) =
      Fintype.card (Region (cellGraph S)) - Fintype.card J - 1 := by
  classical
  let W := vectorSpan ℝ (B (q := q) (s := s) (t := t) L)
  let Lp := project M S L st hq bc ho
  let F : W →ₗ[ℝ] (Region (cellGraph S) → ℝ) := Lp.domRestrict W
  have inj : Function.Injective F := (injective_iff_map_eq_zero F).2 (by
    intro x h
    apply Subtype.ext
    exact permitted_zero M S L st hq bc ho x.val
      (span_permitted M S L st hq bc complete ho x.property) h)
  let e := LinearEquiv.ofInjective F inj
  have E : LinearMap.range F = vectorSpan ℝ (Q (cellGraph S)) := by
    dsimp only [F]
    rw [LinearMap.range_domRestrict]
    have H := AffineMap.vectorSpan_image_eq_submodule_map Lp.toAffineMap
      (s := B (q := q) (s := s) (t := t) L)
    change Submodule.map Lp W = vectorSpan ℝ (Lp '' B (q := q) (s := s) (t := t) L) at H
    rw [H,map_to_Q M S L st hq bc complete ho]
  exact e.finrank_eq.trans (E.symm ▸ opened_dimension M S L st hq bc ho)

end TIR3.RegionAffine

#print axioms TIR3.RegionAffine.map_to_Q
#print axioms TIR3.RegionAffine.affine_span_inj
#print axioms TIR3.RegionAffine.balanced_dimension
