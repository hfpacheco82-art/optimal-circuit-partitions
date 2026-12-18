import TIR3K4Geometry
import TIR3K4Arithmetic
import AM13Reindex

open scoped BigOperators
open Finset
open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators TIR2.M08.V88
open TIR2.CP07.V99.AM11 TIR2.V87.AM13
open TIR2V106Data TIR2V106OddRows TIR2V106Witness TIR2V106MinimalRank
set_option maxHeartbeats 1600000

namespace TIR3.K4FullLP
open TIR3.K4Geometry

noncomputable section

abbrev Catalogue := LCols (openSig label 0)

def selected : Fin 15 ↪ Catalogue :=
  ⟨fun j => ⟨support j,literal_circuit j⟩,
    fun _ _ h => support_injective (congrArg Subtype.val h)⟩

def listed : Finset Catalogue := univ.map selected

def z : Catalogue → ℝ := fun c =>
  if c ∈ listed then (1:ℝ)/3 else 0

theorem z_selected (j : Fin 15) : z (selected j) = zStar j := by
  simp [z,listed,zStar]

theorem sum_support (f : Catalogue → ℝ) :
    (∑ c, z c * f c) = ∑ j : Fin 15, zStar j * f (selected j) := by
  classical
  calc
    _ = ∑ c ∈ listed, ((1:ℝ)/3) * f c := by
      unfold z
      simp only [ite_mul,zero_mul, ← Finset.sum_filter]
      rw [show univ.filter (fun c => c ∈ listed) = listed by simp]
    _ = ∑ j : Fin 15, zStar j * f (selected j) := Finset.sum_map _ _ _

theorem adjacent_complete : ∀ s t : Vertex, s ≠ t → Adjacent k4 s t := by
  unfold Adjacent
  decide

theorem biconnected : Biconn (Adjacent k4) := by
  intro u s t hs ht
  by_cases h : s = t
  · subst t
    exact .refl
  · exact Relation.ReflTransGen.single ⟨hs,ht,adjacent_complete s t h⟩

theorem idx_lt (p : Point) : idx p < 16 := by
  have h := p.1.isLt
  have h' := p.2.isLt
  unfold idx
  omega

theorem point_idx (p : Point) : point (idx p) = p := by
  revert p
  decide

theorem idx_point (i : Fin 16) : idx (point i.val) = i.val := by
  revert i
  decide

def indexEquiv : Point ≃ Fin 16 where
  toFun p := ⟨idx p,idx_lt p⟩
  invFun i := point i.val
  left_inv := point_idx
  right_inv i := Fin.ext (idx_point i)

def toMask (H : Finset Point) : Fin 16 → ZMod 2 :=
  fun i => if point i.val ∈ H then 1 else 0

theorem odd_mask (H : Finset Point) (hH : Odd H.card) : ∑ i, toMask H i = 1 := by
  have E : (∑ i, toMask H i) = (∑ p : Point, if p ∈ H then (1:ZMod 2) else 0) := by
    symm
    exact indexEquiv.sum_comp (toMask H)
  rw [E, ← Finset.sum_filter]
  simp [ZMod.eq_one_iff_odd,hH]

theorem trace_intersection (H : Finset Point) (j : Fin 15) :
    trace (toMask H) j = ((H ∩ support j).card : ZMod 2) := by
  unfold trace
  rw [← indexEquiv.sum_comp]
  have A (p : Point) :
      B (indexEquiv p) j * toMask H (indexEquiv p) =
        if p ∈ H ∩ support j then (1 : ZMod 2) else 0 := by
    have e : TIR2V106Data.bit (masks[j.val]!) (idx p) = 0 ∨
        TIR2V106Data.bit (masks[j.val]!) (idx p) = 1 := by
      unfold TIR2V106Data.bit
      omega
    simp only [List.getElem!_eq_getElem?_getD, show (default : ℕ) = 0 from rfl] at e
    rcases e with e | e <;> by_cases hp : p ∈ H <;>
      simp [B,toMask,indexEquiv,point_idx,support, e,hp]
  simp_rw [A, ← Finset.sum_filter]
  rw [show univ.filter (fun p => p ∈ H ∩ support j) = H ∩ support j from Finset.ext (by simp)]
  simp

theorem feasible : LiteralFeasible (openSig label 0) z := by
  refine ⟨fun c => by unfold z; split <;> norm_num, ?_, ?_⟩
  · intro p
    rw [sum_support]
    have H := coverage (indexEquiv p)
    have E (j : Fin 15) : (if p ∈ (selected j).val then (1:ℝ) else 0) =
        (TIR2V106Data.bit (masks[j.val]!) (indexEquiv p).val : ℝ) := by
      have e : TIR2V106Data.bit (masks[j.val]!) (idx p) = 0 ∨
          TIR2V106Data.bit (masks[j.val]!) (idx p) = 1 := by
        unfold TIR2V106Data.bit
        omega
      simp only [List.getElem!_eq_getElem?_getD, show (default : ℕ) = 0 from rfl] at e
      rcases e with e|e <;> simp [selected,support,indexEquiv,e]
    simp_rw [E, mul_comm (zStar _)]
    exact H
  · intro H hH
    rw [sum_support]
    have h := odd_feasible (toMask H) (odd_mask H hH)
    rw [TIR2V106OddRows.active,Finset.sum_filter] at h
    have E (j : Fin 15) : trace (toMask H) j ≠ 0 ↔ Odd (H ∩ (selected j).val).card := by
      rw [trace_intersection,ZMod.ne_zero_iff_odd]
      rfl
    simp only [mul_ite,mul_one,mul_zero]
    simpa only [E] using h

theorem value : (∑ c, z c) = 5 := by
  have h := sum_support (fun _ => 1)
  simp only [mul_one] at h
  rw [h, objective]

theorem terminalLeft : terminalMass label 0 0 z = 1 := by
  unfold terminalMass
  rw [sum_support]
  have EA : ∀ j : Fin 15, ((∑ p ∈ support j, terminal 0 p) = 1) ↔
      flags (masks[j.val]!) = (1,0) := by decide
  have E (j : Fin 15) : ((∑ p ∈ (selected j).val, halfSig label 0 0 p) = 1) ↔
      flags (masks[j.val]!) = (1,0) := EA j
  simp only [E,mul_ite,mul_one,mul_zero]
  exact terminals.1

theorem terminalRight : terminalMass label 0 1 z = 1 := by
  unfold terminalMass
  rw [sum_support]
  have EA : ∀ j : Fin 15, ((∑ p ∈ support j, terminal 1 p) = 1) ↔
      flags (masks[j.val]!) = (0,1) := by decide
  have E (j : Fin 15) : ((∑ p ∈ (selected j).val, halfSig label 1 0 p) = 1) ↔
      flags (masks[j.val]!) = (0,1) := EA j
  simp only [E,mul_ite,mul_one,mul_zero]
  exact terminals.2.1

theorem optimal (w : Catalogue → ℝ) (hw : LiteralFeasible (openSig label 0) w)
    (hleft : terminalMass label 0 0 w = 1) (hright : terminalMass label 0 1 w = 1) :
    (∑ c, w c) ≤ ∑ c, z c := by
  have h := (arbitrary_labelling_optimum label (0 : Edge)
      (by decide : (0 : Vertex) ≠ 1) (by decide : k4.ends 0 = {0,1}) biconnected).1
      w hw hleft hright
  rw [value]
  norm_num at h ⊢
  exact h

def testMask (j : Fin 15) : Finset Point :=
  univ.filter (fun p => TIR2V106Data.bit (rows[j.val]!) (idx p) = 1)

theorem test_odd : ∀ j : Fin 15, Odd (testMask j).card := by decide

theorem test_match : ∀ i j : Fin 15,
    (if Odd (testMask i ∩ support j).card then (1:ℤ) else 0) = A i.val j.val := by decide

theorem extremal (x y : Catalogue → ℝ) (a : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hx : LiteralFeasible (openSig label 0) x) (hy : LiteralFeasible (openSig label 0) y)
    (hm : ∀ c, z c = a * x c + (1-a) * y c) :
    x = z ∧ y = z := by
  have off (c : Catalogue) (h : c ∉ listed) : x c = 0 ∧ y c = 0 :=
    zero_coordinate_inherited x y z a ha ha' hx.1 hy.1 hm c (by simp [z,h])
  have onRows (w : Catalogue → ℝ) (hw : LiteralFeasible (openSig label 0) w)
      (h0 : ∀ c ∉ listed, w c = 0) (i : Fin 15) :
      1 ≤ (tight.mulVec (w ∘ selected)) i := by
    have H := hw.2.2 (testMask i) (test_odd i)
    have weight (c : Catalogue) : w c = if c ∈ listed then w c else 0 := by
      split_ifs with h
      · rfl
      · exact h0 c h
    have restricted :
        (∑ c, w c * (if Odd (testMask i ∩ c.val).card then 1 else 0)) =
          ∑ c ∈ listed, w c * (if Odd (testMask i ∩ c.val).card then 1 else 0) := by
      calc
        _ = ∑ c, (if c ∈ listed then w c else 0) * (if Odd (testMask i ∩ c.val).card then 1 else 0) :=
          Finset.sum_congr rfl fun c _ => congrArg (fun r : ℝ => r * _) (weight c)
        _ = _ := by
          simp only [ite_mul,zero_mul,← Finset.sum_filter]
          rw [show univ.filter (fun c => c ∈ listed) = listed by simp]
    rw [restricted] at H
    rw [listed, sum_map] at H
    convert H using 1
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    congr 1
    have M := congrArg (fun z : ℤ => (z:ℝ)) (test_match i j)
    simpa [tight,selected,apply_ite] using M.symm
  have hh := TIR3.K4Arithmetic.unique_if_tight (x ∘ selected) (y ∘ selected) a ha ha'
    (onRows x hx (fun c h => (off c h).1)) (onRows y hy (fun c h => (off c h).2))
    (funext fun j => by simpa only [z_selected,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hm (selected j))
  constructor <;> funext c
  · by_cases h : c ∈ listed
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      exact (congrFun hh.1 j).trans (z_selected j).symm
    · simpa [z,h] using (off c h).1
  · by_cases h : c ∈ listed
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      exact (congrFun hh.2 j).trans (z_selected j).symm
    · simpa [z,h] using (off c h).2

theorem count_positive : (univ.filter (fun c : Catalogue => 0 < z c)).card = 15 := by
  classical
  have E : univ.filter (fun c : Catalogue => 0 < z c) = listed := by
    ext c
    by_cases h : c ∈ listed <;> simp [z,h]
  rw [E,listed,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem individual_denominator : (Rat.divInt 1 3).den = 3 := by decide

#print axioms feasible
#print axioms value
#print axioms optimal
#print axioms terminalLeft
#print axioms terminalRight
#print axioms extremal
#print axioms count_positive
#print axioms individual_denominator

end
end TIR3.K4FullLP
