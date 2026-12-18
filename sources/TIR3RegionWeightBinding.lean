import TIR3ExteriorRead
import TIR3ExactRegion
import TIR3LocalRegionWeights

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.RegionConnectivity TIR3.RegionReadout
open TIR3.LocalRegionWeights

namespace TIR3.RegionWeightBinding
variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] [DecidableEq J] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

theorem unit_card (L L' : Labelling G) (D : Finset (V × Fin 4)) (u : V) :
    unit (maskSubset (relabel L L' D) u) ↔ (atVertex D u).card = 1 := by
  have K : ∀ k : Fin 16, unit k ↔ TIR3.RemainingColumn.bits k = 1 := by decide
  rw [K,TIR3.RemainingColumn.bits,bits_card,reindex_local,relabel,Finset.card_map]

theorem flag_read {u w : V} {e : E} (ell : Labels G u w e) (L : Labelling G)
    (D : Finset (V × Fin 4)) (j : Fin 3) :
    (flag (maskSubset (relabel L (toLabelling ell) D) u) j : ℝ) =
      active L u (ell.edge u j).val D := by
  rw [flag_active u e u w ell,active,relabel_half,← active]

theorem flags_region_at_port (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
    (L : Labelling G) (D : Finset (V × Fin 4)) (R : Cells S → Prop)
    (hR : toPointSet (regionMask M S L R) = D) {u : V} {f : E} (hf : f ∈ ports G u) :
    ∃ j : Fin 3, L.port u j = f ∧ (active L u f D = 1 ↔ regionFlag M S L R u j) := by
  obtain ⟨j,rfl⟩ := port_onto L u f hf
  refine ⟨j,rfl,?_⟩
  rw [active_flag L D u j,← hR,show fromPointSet (toPointSet (regionMask M S L R)) =
    regionMask M S L R from pointSetEquiv.left_inv _,TIR3.RegionIdentify.flag_mask]

theorem trio_no_unit (v u : V) :
    (atVertex (toPointSet (singleTrio v)) u).card ≠ 1 := by
  classical
  have K : ∀ k : Fin 16, (∀ j : Fin 4, bit k j.val = 0) → TIR3.RemainingColumn.bits k = 0 := by decide
  have Q : ∀ k : Fin 16, (∀ j : Fin 4, bit k j.val = bit 7 j.val) →
      TIR3.RemainingColumn.bits k = 3 := by decide
  have T (j : Fin 4) := mem_toPointSet (singleTrio v) u j
  rw [← bits_card]
  change TIR3.RemainingColumn.bits (maskSubset (toPointSet (singleTrio v)) u) ≠ 1
  by_cases h : u = v
  · have H (j : Fin 4) : bit (maskSubset (toPointSet (singleTrio v)) u) j.val = bit 7 j.val := by
      have K' : ∀ j : Fin 4, selected cornerTrio j = true ↔ bit 7 j.val = 1 := by decide
      have B : ∀ j : Fin 4, bit 7 j.val ≤ 1 := by decide
      have E : (u,j) ∈ toPointSet (singleTrio v) ↔ bit 7 j.val = 1 := by
        rw [T j,singleTrio,if_pos h,K']
      rw [bit_maskSubset]
      by_cases g : bit 7 j.val = 1
      · rw [if_pos (E.mpr g),g]
      · rw [if_neg (fun b => g (E.mp b))]
        have q := B j
        omega
    rw [Q _ H]
    decide
  · have H (j : Fin 4) : bit (maskSubset (toPointSet (singleTrio v)) u) j.val = 0 := by
      have K' : ∀ j : Fin 4, selected zeroMask j = false := by decide
      simp only [bit_maskSubset,T j,singleTrio,h,if_false,K',Bool.false_eq_true]
    rw [K _ H]
    decide

theorem residual_no_unit (v w u : V) (ne : v ≠ w) (a b : Fin 3) :
    (atVertex (TIR3.ExactLocalPieces.pairAt v a ∪ TIR3.ExactLocalPieces.pairAt w b) u).card ≠ 1 := by
  classical
  have local_eq (x : V) (j : Fin 3) :
      atVertex (TIR3.ExactLocalPieces.pairAt x j) u =
        if x = u then TIR3.ExactLocalPieces.pairAt x j else ∅ := by
    ext ⟨y,k⟩
    by_cases h : x = u <;> simp [atVertex,TIR3.ExactLocalPieces.pairAt,Prod.ext_iff,h] <;> aesop
  have parts : atVertex (TIR3.ExactLocalPieces.pairAt v a ∪ TIR3.ExactLocalPieces.pairAt w b) u =
      atVertex (TIR3.ExactLocalPieces.pairAt v a) u ∪ atVertex (TIR3.ExactLocalPieces.pairAt w b) u :=
    Finset.filter_union ..
  have card (x : V) (j : Fin 3) : (TIR3.ExactLocalPieces.pairAt x j).card = 2 := by
    have H : ∀ j : Fin 3, (3 : Fin 4) ≠ j.castSucc := by decide
    simp [TIR3.ExactLocalPieces.pairAt,H]
  rw [parts,local_eq,local_eq]
  by_cases h : v = u <;> by_cases k : w = u <;> simp_all [card]

theorem active_zero_or_one (L : Labelling G) (D : Finset (V × Fin 4)) (u : V) (f : E) :
    active L u f D = 0 ∨ active L u f D = 1 := by unfold active; split <;> simp

theorem flag_at_relabel {u w : V} {e : E} (ell : Labels G u w e) (L : Labelling G)
    (D : Finset (V × Fin 4)) (j : Fin 3) :
    (flag (maskSubset (relabel L (toLabelling ell) D) u) j = 1 ↔ active L u (ell.edge u j).val D = 1) ∧
    (flag (maskSubset (relabel L (toLabelling ell) D) u) j = 0 ↔ ¬ active L u (ell.edge u j).val D = 1) := by
  have K := flag_read ell L D j
  constructor
  · rw [← K]; exact_mod_cast Iff.rfl
  · rw [← K]
    have B : ∀ (k : Fin 16) (j : Fin 3), flag k j = 0 ↔ flag k j ≠ 1 := by decide
    rw [B]
    exact_mod_cast Iff.rfl

theorem unit_weight_read {u w : V} {e : E} (ell : Labels G u w e) (L : Labelling G)
    (D : Finset (V × Fin 4)) (j : Fin 3) :
    (unit (maskSubset (relabel L (toLabelling ell) D) u) ∧
      flag (maskSubset (relabel L (toLabelling ell) D) u) j = 1) ↔
      (atVertex D u).card = 1 ∧ active L u (ell.edge u j).val D = 1 := by
  rw [unit_card,(flag_at_relabel ell L D j).1]

theorem card_of_active {u w : V} {e : E} (ell : Labels G u w e) (L : Labelling G)
    (D : Finset (V × Fin 4)) (j : Fin 3) (one : (atVertex D u).card ≤ 1)
    (h : active L u (ell.edge u j).val D = 1) :
    (atVertex D u).card = 1 := by
  have H (k : Fin 16) (j : Fin 3) :
      TIR3.RemainingColumn.bits k ≤ 1 → flag k j = 1 → TIR3.RemainingColumn.bits k = 1 :=
    (by decide : ∀ (k : Fin 16) (j : Fin 3), TIR3.RemainingColumn.bits k ≤ 1 →
      flag k j = 1 → TIR3.RemainingColumn.bits k = 1) k j
  let k := maskSubset (relabel L (toLabelling ell) D) u
  have eq : TIR3.RemainingColumn.bits k = (atVertex D u).card := by
    rw [TIR3.RemainingColumn.bits,show k = maskSubset (relabel L (toLabelling ell) D) u from rfl,
      bits_card,reindex_local,relabel,Finset.card_map]
  exact eq ▸ H _ j (eq.symm ▸ one) ((flag_at_relabel ell L D j).1.mpr h)

/-- Bind the chart's side and boundary indicators to the actual sum of the
masses of region circuits, at two designated exterior incidences. -/
theorem bind {u w : V} {e : E} (ell : Labels G u w e) (L : Labelling G)
    (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i)
    (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
    (R : I → Cells S → Prop) (c d : Cells S) (j l : Fin 3)
    (hd : ∀ i, 0 < z i →
      ((atVertex (C i) u).card ≤ 1 ∧
        (active L u (ell.edge u j).val (C i) = 1 ↔ R i c) ∧
        (active L u (ell.edge u l).val (C i) = 1 ↔ R i d)) ∨
      ((atVertex (C i) u).card ≠ 1 ∧ ¬ R i c)) :
    let m := fun i => maskSubset (relabel L (toLabelling ell) (C i)) u
    weight m z (side j) = (∑ i, if R i c then z i else 0) ∧
      weight m z (boundary j l) = (∑ i, if R i c ∧ ¬ R i d then z i else 0) := by
  classical
  dsimp only
  have point (i : I) (hi : 0 < z i) :
      let m := maskSubset (relabel L (toLabelling ell) (C i)) u
      (unit m ∧ flag m j = 1 ↔ R i c) ∧
      (unit m ∧ flag m j = 1 ∧ flag m l = 0 ↔ R i c ∧ ¬ R i d) := by
    dsimp only
    have read := unit_weight_read ell L (C i) j
    have off := (flag_at_relabel ell L (C i) l).2
    rcases hd i hi with ⟨one,jR,lR⟩|⟨h,no⟩
    · have eq : (unit (maskSubset (relabel L (toLabelling ell) (C i)) u) ∧
          flag (maskSubset (relabel L (toLabelling ell) (C i)) u) j = 1) ↔ R i c :=
        read.trans ⟨fun h => jR.mp h.2, fun h => ⟨card_of_active ell L (C i) j one (jR.mpr h),jR.mpr h⟩⟩
      exact ⟨eq,by rw [← and_assoc,eq,off,lR]⟩
    · simp [read,h,no,unit_card L (toLabelling ell)]
  constructor <;> apply Finset.sum_congr rfl <;> intro i _
  · rcases (hz i).eq_or_lt with h|h
    · rw [← h]; simp
    · simp [side,(point i h).1]
  · rcases (hz i).eq_or_lt with h|h
    · rw [← h]; simp
    · simp [boundary,(point i h).2]

end TIR3.RegionWeightBinding

#print axioms TIR3.RegionWeightBinding.bind
#print axioms TIR3.RegionWeightBinding.trio_no_unit
#print axioms TIR3.RegionWeightBinding.residual_no_unit
