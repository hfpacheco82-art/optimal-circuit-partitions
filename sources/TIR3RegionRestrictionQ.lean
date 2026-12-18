import TIR3RegionProjection

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators TIR3.MixtureAlgebra TIR3.MixtureTransfer TIR3.BalancedHull
open TIR3.RegionConnectivity TIR3.RegionReadout TIR3.RegionRestriction TIR3.RegionBoundary
open TIR3.TreeConvexCover TIR3.TreePartitionExtract TIR3.PartitionCut TIR3.TreeRegionGeometry
open TIR3.RegionFamily TIR3.RegionProjection TIR3.IncidenceReduced

namespace TIR3.RegionRestrictionQ
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

theorem read_region {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (ho : ∀ i, ¬ Ends (M := M) s t i)
    (c : LCols (openSig L q)) (P : Cells S → Prop) (h : Good M S L c.val P) :
    ∀ v, P v ↔ ∃ r : Region (cellGraph S), col M S L st hq bc ho r = c ∧ contains (cellGraph S) r v := by
  classical
  rcases h with ⟨single,nonempty,conn,eq⟩|⟨nu,np⟩
  · let U := Finset.univ.filter P
    have H (v : Cells S) : v ∈ U ↔ P v := by simp [U]
    have eqR : (fun c => c ∈ U) = P := funext (fun c => propext (H c))
    let r : Region (cellGraph S) := ⟨U, by change ∃ v, v ∈ U; rw [eqR]; exact nonempty, by rw [eqR]; exact conn⟩
    have re : contains (cellGraph S) r = P := eqR
    have col_eq : col M S L st hq bc ho r = c :=
      Subtype.ext (by change toPointSet (regionMask M S L (contains (cellGraph S) r)) = _
                      rw [re]; exact eq)
    intro v
    constructor
    · exact fun h => ⟨r,col_eq,(congrFun re v).symm ▸ h⟩
    · rintro ⟨r',he,hv⟩
      have E : r' = r := pts_injective M S L (congrArg Subtype.val (he.trans col_eq.symm))
      exact (congrFun re v) ▸ (E ▸ hv)
  · intro v
    constructor
    · exact fun h => (np v h).elim
    · rintro ⟨r,rr,_⟩
      have U : Unit c.val := rr ▸ col_unit M S L st hq bc ho r
      obtain ⟨⟨w,j⟩,hj⟩ := c.property.1
      have H : 0 < (atVertex c.val w).card :=
        Finset.card_pos.mpr ⟨(w,j),Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
      have D := U w
      exact (nu w (by omega)).elim

theorem physical_native {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (z : LCols (openSig L q) → ℝ) (hz : BalancedOpt L q s t z) :
    let I := {c : LCols (openSig L q) // 0 < z c}
    ∃ P : I → Cells S → Prop,
      (∀ i, Good M S L i.val.val (P i)) ∧
      (∀ v, (∑ i : I, if P i v then z i.val else 0) = 1) ∧
      (∀ i : I, ¬ Unit i.val.val →
        (∃ a, i.val.val = TIR3.NonunitaryMasks.residual M L a) ∨ ∃ v, i.val.val = toPointSet (singleTrio v)) := by
  classical
  intro I
  let C (i : I) := i.val.val
  let w (i : I) := z i.val
  obtain ⟨hpos,hcov,hodd,opt,hs,ht,bal⟩ := reduce L hz
  have circ (i : I) : _root_.M08.V85.Circuit (openSig L q) (C i) := i.val.property
  have nz (i : I) : 0 ≤ w i := i.property.le
  have sub_sum (f : LCols (openSig L q) → ℝ) : (∑ i : I, w i * f i.val) = ∑ c, z c * f c :=
    weightedSupport z hpos f
  have cov (p : V × Fin 4) : (∑ i : I, w i * (if p ∈ C i then 1 else 0)) = 1 :=
    (sub_sum (fun c => if p ∈ c.val then 1 else 0)).trans (hcov p)
  have odd (u : V) (j : Fin 3) : 1 ≤ ∑ i : I, w i *
      (if Odd ((TIR3.IncidenceReduced.row u j) ∩ C i).card then 1 else 0) :=
    (sub_sum (fun c => if Odd ((TIR3.IncidenceReduced.row u j) ∩ c.val).card then 1 else 0)).symm ▸ hodd u j
  have W : mass L C w s q = 1 :=
    (sub_sum (fun c => active L s q c.val)).trans hs
  have obj : (∑ i : I, w i) = (Fintype.card V : ℝ) + 1 := by
    simpa only [mul_one] using (sub_sum (fun _ => 1)).trans (by simpa only [mul_one] using opt)
  have hB (i : I) : (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p :=
    bal i.val i.property
  obtain ⟨P,good,cover,_⟩ := TIR3.PhysicalRegionWeights.network_weights L C w q s t st hq bc
    circ hB nz cov odd W obj M S complete ho
  exact ⟨P,fun i => good i i.property,cover,fun i => TIR3.NonunitarySupport.original L C w q s t st hq bc
    circ hB nz cov odd W obj M complete i i.property⟩

theorem projection_mem {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (z : LCols (openSig L q) → ℝ) (hz : BalancedOpt L q s t z) :
    project M S L st hq bc ho z ∈ Q (cellGraph S) := by
  classical
  obtain ⟨P,good,cover,_⟩ := physical_native M S L st hq bc complete ho z hz
  have nz := hz.1.1
  refine (qw_iff (cellGraph S) _).2 ⟨fun r => nz _, fun v => ?_⟩
  let C := col M S L st hq bc ho
  have inj : Function.Injective C := fun a b eq => pts_injective M S L (congrArg Subtype.val eq)
  let A := (Finset.univ : Finset (Region (cellGraph S))).filter (fun r => contains (cellGraph S) r v)
  have D (i : {c // 0 < z c}) : P i v ↔ i.val ∈ A.image C := by
    rw [read_region M S L st hq bc ho i.val (P i) (good i) v,Finset.mem_image]
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have E := weightedSupport z nz (fun c => if c ∈ A.image C then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at E
  have H := cover v
  have H' : (∑ i : {c // 0 < z c}, if i.val ∈ A.image C then z i.val else 0) = 1 := by
    refine Eq.trans ?_ H
    apply Finset.sum_congr rfl
    intro i _
    exact if_congr (D i).symm rfl rfl
  rw [← H',E]
  change (∑ r, if contains (cellGraph S) r v then z (C r) else 0) = _
  rw [← Finset.sum_filter]
  change (∑ r ∈ A, z (C r)) = _
  rw [← Finset.sum_image (fun _ _ _ _ h => inj h)]
  rw [← Finset.sum_filter]
  rw [show Finset.univ.filter (· ∈ A.image C) = A.image C by ext; simp]

end TIR3.RegionRestrictionQ

#print axioms TIR3.RegionRestrictionQ.read_region
#print axioms TIR3.RegionRestrictionQ.projection_mem
