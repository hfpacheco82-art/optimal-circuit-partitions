import AM13SelectedFamily
import TIR3ClassificationBase
import TIR3OriginalResiduals
import TIR3OriginalClosedRigidity
import TIR3ExactResidual
import TIR3SplitFrame
import TIR3SeparatorSides
import AM13PhysicalLocalize
import AM13ColourLocalize

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.SplitFrame TIR3.NumberingRoundtrip TIR2.AM13.Tree
open TIR3.PhysicalPalettePaths TIR3.TricolourGraph TIR2.AM13.Colour

open _root_.AM11.V98

open _root_.AM11.V98 TIR2.M08.V88
namespace TIR3.MasterEquality
set_option linter.unusedSectionVars false

theorem partition_ext {P : Type*} [Fintype P] [DecidableEq P]
    {p q : CP07V98.Partition P} (h : p.closed = q.closed) : p = q := by
  cases p; cases q; cases h; rfl

theorem fromOwners_closed_iff {P X : Type*} [Fintype P] [DecidableEq P]
    [Fintype X] (g : P → X) (j : X) (hg : Function.Surjective g) (C : Finset P) :
    C ∈ (fromOwners g j hg).closed ↔ C ∈ Set.range (fibres g) ∧ C ≠ fibres g j := by
  classical
  constructor
  · intro hc
    obtain ⟨i,hi,hiC⟩ := Finset.mem_map.mp hc
    change fibres g i = C at hiC
    exact ⟨⟨i,hiC⟩,fun eq => (mem_filter.mp hi).2 (fibres_injective g hg (hiC.trans eq))⟩
  · rintro ⟨⟨i,hi⟩,ne⟩
    exact Finset.mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun eq => ne (hi.symm.trans (congrArg (fibres g) eq))⟩,hi⟩

theorem owner_equality {P I J : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [Fintype J] (r : P → I) (q : P → J) (b : I) (c : J)
    (hr : Function.Surjective r) (hq : Function.Surjective q)
    (h : Set.range (fibres r) = Set.range (fibres q))
    (hmark : fibres r b = fibres q c) :
    fromOwners r b hr = fromOwners q c hq := by
  apply partition_ext
  ext C
  rw [fromOwners_closed_iff,fromOwners_closed_iff,h,hmark]

variable {V E I U : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable {G : Network V E} (L : Labelling G)

theorem points_agree (m : V → Mask) : points m = toPointSet m := by
  ext ⟨v,j⟩
  rw [points_iff,mem_toPointSet]
  fin_cases j <;> rfl

theorem halfAt_port (v : V) (j : Fin 3) (m : V → Mask) :
    halfAt L v (L.port v j) m = if flagAt (m v) j = true then 1 else 0 := by
  classical
  rw [halfAt_eq]
  have h : L.port v j ∈ localActive L m v ↔ flagAt (m v) j = true := by
    simp [localActive, (L.port v).injective.eq_iff]
  exact if_congr h rfl rfl

theorem range_to_partition (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) (b : I)
    (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (M : SplitSpec (I := U) (Adjacent G)) (B : SideLabels M)
    (noOpen : ∀ i, ¬ Ends (M := M) s t i) (x y : Copy B)
    (hx : x.orig = s) (hy : y.orig = t) (hxy : x.bits = y.bits)
    (A : Finset U)
    (hRange : Set.range m =
      Set.range (allColumn (L := restrictLabels M B (· ∈ A))
        (fromLabelling L) (netSym (G := G)))) :
    fromOwners r b (alt_surj r m own (fun i => (hm i).1)) =
      physicalPartition M B (fromLabelling L) netSym netIrr
        (cubic_numbering (fromLabelling L)) bc (⟨st,e,hend⟩) noOpen x A := by
  classical
  let N := fromLabelling L
  let q := chosenOwner M B N (netSym (G := G)) (netIrr (G := G)) A
  let c := cell M B A x
  let D : SelectIndex M B A → V → Mask := allColumn N (netSym (G := G))
  have hr (i : I) : fibres r i = points (m i) := by
    ext p
    rw [mem_fibres,points_agree,own]
  have hq (k : SelectIndex M B A) : fibres q k = points (D k) :=
    chosen_owner_fibre_masks M B N netSym netIrr A k
  have hset : Set.range (fibres r) = Set.range (fibres q) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      obtain ⟨k,hk⟩ := (Set.ext_iff.mp hRange (m i)).mp ⟨i,rfl⟩
      exact ⟨k,(hq k).trans ((congrArg points hk).trans (hr i).symm)⟩
    · rintro _ ⟨k,rfl⟩
      obtain ⟨i,hi⟩ := (Set.ext_iff.mp hRange (D k)).mpr ⟨k,rfl⟩
      exact ⟨i,(hr i).trans ((congrArg points hi).trans (hq k).symm)⟩
  have hs : Adjacent G s t := ⟨st,e,hend⟩
  obtain ⟨j,hj⟩ := (N.adjNbr s t).mp hs
  have port : L.port s j = e := by
    rw [← port_roundtrip L s j]
    apply G.simple
    change G.ends (portEdge N s j) = G.ends e
    rw [TIR2.AM13.Tree.port_ends,hend]
    exact congrArg (fun a => ({s,a} : Finset V)) hj
  obtain ⟨k,hk⟩ := (Set.ext_iff.mp hRange (m b)).mp ⟨b,rfl⟩
  change D k = m b at hk
  have flag : flagAt (D k s) j = true := by
    have H := hport b
    rw [← hk,← port,halfAt_port] at H
    simpa using H
  have eq : k = c := (lift_identifies_passage M B N netSym netIrr noOpen A x y hx hy hxy j hj k).mp flag
  apply owner_equality r q b c _ _ hset
  rw [hr,hq,← eq,hk]

end TIR3.MasterEquality

#print axioms TIR3.MasterEquality.range_to_partition
