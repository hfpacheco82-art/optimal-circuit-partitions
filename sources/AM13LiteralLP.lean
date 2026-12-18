import AM13TerminalLP
import AM11V99Open
import M08V88LiteralRows

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11
namespace TIR2.V87.AM13
noncomputable section
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {s t : V} {q : E}

def toLabelling (ell : Labels G s t q) : Labelling G where
  port v := ⟨fun i => (ell.edge v i).val, fun _ _ h => (ell.edge v).injective (Subtype.ext h)⟩
  onboard v := by
    ext e
    constructor
    · intro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      exact (ell.edge v i).property
    · intro he
      exact Finset.mem_map.mpr ⟨(ell.edge v).symm ⟨e,he⟩,Finset.mem_univ _,
        congrArg Subtype.val ((ell.edge v).apply_symm_apply ⟨e,he⟩)⟩

private theorem flag_of_bool : ∀ (b : Fin 4 → Bool) (i : Fin 3),
    flag (maskOf b) i = (flagAt (b 0,b 1,b 2,b 3) i).toNat := by decide

private theorem castBool (b : Bool) : ((b.toNat : ℕ) : ZMod 2) = if b then 1 else 0 := by
  cases b <;> decide

theorem flag_half_eq (ell : Labels G s t q) (C : Finset (V × Fin 4)) (v : V) (i : Fin 3) :
    (↑(flag (maskSubset C v) i) : ZMod 2) =
      ∑ p ∈ C, halfSig (toLabelling ell) v ((ell.edge v i).val) p := by
  let L := toLabelling ell
  let m := fromPointSet C
  have H : toPointSet m = C := pointSetEquiv.right_inv C
  rw [← H]
  conv_rhs => change halfAt L v ((ell.edge v i).val) m
  rw [halfAt_eq,show (ell.edge v i).val = L.port v i from rfl]
  simp only [show (L.port v) i ∈ localActive L m v ↔ flagAt (m v) i = true by simp [localActive,(L.port v).injective.eq_iff]]
  rw [H]
  rw [maskSubset,flag_of_bool]
  exact castBool _

theorem coherent_mask_of_open (ell : Labels G s t q) (hst : s ≠ t) (he : G.ends q = {s,t})
    (C : Finset (V × Fin 4)) (hz : ∀ e, ∑ p ∈ C, openSig (toLabelling ell) q p e = 0) :
    coherent (B := incidence ell hst he) (maskSubset C) := by
  rename_i u i v j
  intro hm
  obtain ⟨huv,hij,hq⟩ := hm
  let e := (ell.edge u i).val
  have hu := (mem_ports G u e).mp (ell.edge u i).property
  have hv := (mem_ports G v e).mp (show e ∈ ports G v by dsimp [e]; rw [hij]; exact (ell.edge v j).property)
  have he' : G.ends e = {u,v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩
    · simp [G.loopless,huv]
  let m := fromPointSet C
  have H : toPointSet m = C := pointSetEquiv.right_inv C
  have z := closed_row (toLabelling ell) e huv he' m
  unfold halfAt at z
  rw [H] at z
  change (∑ p ∈ C, openSig (toLabelling ell) q p ⟨e,hq⟩) = _ at z
  rw [hz] at z
  have A := flag_half_eq ell C u i
  have B := flag_half_eq ell C v j
  change (↑(flag (maskSubset C u) i) : ZMod 2) = ∑ p ∈ C, halfSig _ u e p at A
  rw [← hij] at B
  rw [← A,← B] at z
  have bits : ∀ a b : Fin 2, (0 : ZMod 2) = (a.val : ZMod 2) + (b.val : ZMod 2) →
      a.val = b.val := by decide
  exact bits ⟨_,Nat.lt_succ.mpr (flag_bound _ _)⟩ ⟨_,Nat.lt_succ.mpr (flag_bound _ _)⟩ z
where
  flag_bound : ∀ (m : Fin 16) (i : Fin 3), flag m i ≤ 1 := by decide

open TIR2.M08.V88

def minorityRow (v : V) : Finset (V × Fin 4) := {(v,1),(v,2),(v,3)}
private theorem minorityRow_odd (v : V) : Odd (minorityRow v).card := by simp [minorityRow]; decide

private theorem minorityRow_cast (C : Finset (V × Fin 4)) (v : V) :
    (flag (maskSubset C v) 0 : ℝ) = if Odd ((minorityRow v) ∩ C).card then 1 else 0 := by
  let f : Fin 4 ↪ (V × Fin 4) := ⟨fun i => (v,i), fun a b h => congrArg Prod.snd h⟩
  have H : ((Finset.univ.filter (fun j : Fin 4 => j.val ≠ 0 ∧ (v,j) ∈ C)).map f) =
     (minorityRow v) ∩ C := by
    ext ⟨w,i⟩
    rw [Finset.mem_map]
    fin_cases i <;> simp [f,minorityRow] <;> aesop
  rw [← H,Finset.card_map,flag_maskSubset]
  simp only [Nat.odd_iff,Fin.val_zero]
  have Hbound : ((Finset.univ.filter (fun j : Fin 4 => j.val ≠ 0 ∧ (v,j) ∈ C)).card % 2) < 2 := Nat.mod_lt _ (by decide)
  split_ifs with h
  · rw [h]; norm_num
  · have hh : ((Finset.univ.filter (fun j : Fin 4 => j.val ≠ 0 ∧ (v,j) ∈ C)).card % 2) = 0 := by omega
    rw [hh]; norm_num

def leftMass (ell : Labels G s t q) (z : LCols (openSig (toLabelling ell) q) → ℝ) : ℝ :=
  ∑ c, z c * (if (∑ p ∈ c.val, halfSig (toLabelling ell) s q p) = 1 then 1 else 0)
def rightMass (ell : Labels G s t q) (z : LCols (openSig (toLabelling ell) q) → ℝ) : ℝ :=
  ∑ c, z c * (if (∑ p ∈ c.val, halfSig (toLabelling ell) t q p) = 1 then 1 else 0)

private theorem half_flag_real (ell : Labels G s t q) (v : V) (i : Fin 3)
    (C : Finset (V × Fin 4)) :
    (flag (maskSubset C v) i : ℝ) =
      if (∑ p ∈ C, halfSig (toLabelling ell) v ((ell.edge v i).val) p) = 1 then 1 else 0 := by
  have H := flag_half_eq ell C v i
  rw [← H]
  have Hbound : ∀ (m : Fin 16) (j : Fin 3), flag m j ≤ 1 := by decide
  have B := Hbound (maskSubset C v) i
  have A : flag (maskSubset C v) i = 0 ∨ flag (maskSubset C v) i = 1 := by omega
  rcases A with A|A <;> norm_num [A]

variable (ell : Labels G s t q) (hst : s ≠ t) (he : G.ends q = {s,t})
variable (z : LCols (openSig (toLabelling ell) q) → ℝ)

abbrev lookupMask (c : LCols (openSig (toLabelling ell) q)) := maskSubset c.val

private theorem leftMass_eq :
    leftMass ell z = ∑ c, z c * alpha (B := incidence ell hst he) (lookupMask ell) c := by
  unfold leftMass alpha
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  change _ = (flag (maskSubset c.val s) 0 : ℝ)
  rw [half_flag_real ell s 0 c.val,ell.port_left]

private theorem rightMass_eq :
    rightMass ell z = ∑ c, z c * beta (B := incidence ell hst he) (lookupMask ell) c := by
  unfold rightMass beta
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  change _ = (flag (maskSubset c.val t) 0 : ℝ)
  rw [half_flag_real ell t 0 c.val,ell.port_right]

private theorem hDegrees (hF : LiteralFeasible (openSig (toLabelling ell) q) z)
    (v : V) (j : Fin 4) :
    ∑ c, z c * (bit (lookupMask ell c v) j.val : ℝ) = 1 := by
  have H := hF.2.1 (v,j)
  simpa only [lookupMask,bit_maskSubset,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using H

private theorem hOdd (hF : LiteralFeasible (openSig (toLabelling ell) q) z) (v : V) :
    1 ≤ ∑ c, z c * (flag (lookupMask ell c v) 0 : ℝ) := by
  simp_rw [lookupMask,minorityRow_cast]
  exact hF.2.2 (minorityRow v) (minorityRow_odd v)

private theorem hNonempty (c : LCols (openSig (toLabelling ell) q)) :
    ∃ v, lookupMask ell c v ≠ 0 := by
  obtain ⟨⟨v,j⟩,hp⟩ := c.property.1
  refine ⟨v,fun h => ?_⟩
  have H := bit_maskSubset c.val v j
  change lookupMask ell c v = 0 at h
  change bit (lookupMask ell c v) j.val = _ at H
  rw [h,show bit 0 j.val = 0 from by simp [bit],if_pos hp] at H
  contradiction

theorem literal_exact_slack (hF : LiteralFeasible (openSig (toLabelling ell) q) z)
    (o : BipolarData (incidence ell hst he))
    (hLeft : o.minorityDown s = true) (hRight : o.minorityDown t = false) :
    (∀ v, 0 ≤ localSlack (lookupMask ell) z v) ∧
    (∀ c, 0 ≤ circuitSlack (B := incidence ell hst he) (lookupMask ell) c) ∧
    4 * ((Fintype.card V : ℝ) + (leftMass ell z + rightMass ell z) / 2 - (∑ c, z c)) =
        (∑ v, localSlack (lookupMask ell) z v) +
        (∑ c, z c * circuitSlack (B := incidence ell hst he) (lookupMask ell) c) := by
  refine ⟨fun v => sub_nonneg.mpr (hOdd ell z hF v), ?_, ?_⟩
  · exact circuitSlack_nonnegative (lookupMask ell) o hLeft hRight
      (fun c => coherent_mask_of_open ell hst he c.val c.property.2.1) (hNonempty ell)
  · rw [leftMass_eq ell hst he,rightMass_eq ell hst he]
    exact exact_slack (lookupMask ell) z (hDegrees ell z hF)

theorem literal_two_terminal_upper (hF : LiteralFeasible (openSig (toLabelling ell) q) z)
    (o : BipolarData (incidence ell hst he))
    (hLeft : o.minorityDown s = true) (hRight : o.minorityDown t = false)
    (l1 : leftMass ell z = 1) (r1 : rightMass ell z = 1) :
    (∑ c, z c) ≤ (Fintype.card V : ℝ) + 1 := by
  apply two_terminal_upper (lookupMask ell) z o hLeft hRight
    (fun c => coherent_mask_of_open ell hst he c.val c.property.2.1) (hNonempty ell)
    hF.1 (hDegrees ell z hF) (hOdd ell z hF)
  · rwa [← leftMass_eq ell hst he]
  · rwa [← rightMass_eq ell hst he]

theorem literal_upper_saturation (hF : LiteralFeasible (openSig (toLabelling ell) q) z)
    (o : BipolarData (incidence ell hst he))
    (hLeft : o.minorityDown s = true) (hRight : o.minorityDown t = false)
    (l1 : leftMass ell z = 1) (r1 : rightMass ell z = 1) :
    (∑ c, z c) = (Fintype.card V : ℝ) + 1 ↔
      (∀ v, localSlack (lookupMask ell) z v = 0) ∧
      (∀ c, 0 < z c → circuitSlack (B := incidence ell hst he) (lookupMask ell) c = 0) := by
  have H := literal_exact_slack ell hst he z hF o hLeft hRight
  apply upper_saturation _ _ (hDegrees ell z hF) hF.1 H.1 H.2.1
  · rwa [← leftMass_eq ell hst he]
  · rwa [← rightMass_eq ell hst he]

#print axioms literal_exact_slack
#print axioms literal_two_terminal_upper
#print axioms literal_upper_saturation

end
end TIR2.V87.AM13
