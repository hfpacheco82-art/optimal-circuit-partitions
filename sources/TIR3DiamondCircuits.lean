import TIR3DiamondSignatures
import TIR3DiamondConnected

open scoped Classical BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge TIR2.M08.V88
open TIR3.DiamondGraph TIR3.DiamondParity TIR3.DiamondSignatures
namespace TIR3.DiamondCircuits
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {e : E} {u v : V} (L : Labelling G)
variable (uv : u ≠ v) (he : G.ends e = {u,v})
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

def opening (q : E) (qe : q ≠ e) : EX e := .inl ⟨q,qe⟩

noncomputable abbrev rows (q : E) (qe : q ≠ e) (p : Old V ⊕ New) (f : OpenRows (opening q qe)) :=
  sig₂ L uv he p f.val

theorem opening_end {q : E} (qe : q ≠ e) {s t : V} (h : G.ends q = {s,t}) :
    (expand e u v L uv he).ends (opening q qe) = {Sum.inl s, Sum.inl t} := by
  change (G.ends q).map Function.Embedding.inl = _
  simp [h]

def bit (B : Finset New) (i : Fin 4) : ZMod 2 := if (i,3) ∈ B then 1 else 0

theorem row_on_stars (B : Finset New) (hB : B ⊆ stars) (k : Fin 7) :
    (∑ p ∈ B, sig₂ L uv he (.inr p) (.inr k)) = ∑ a ∈ newEnds k, bit B a := by
  classical
  have per (a : Fin 4) :
      (∑ j : Fin 4, if (a,j) ∈ B then sig₂ L uv he (.inr (a,j)) (.inr k) else 0) =
        if a ∈ newEnds k then bit B a else 0 := by
    have H (j : Fin 4) (nj : j ≠ 3) : (a,j) ∉ B :=
      fun m => nj ((mem_stars _).mp (hB m))
    rw [Finset.sum_eq_single 3 (fun j _ hj => by simp [H j hj]) (by simp)]
    rw [new_star,bit]
    by_cases ha : a ∈ newEnds k <;> by_cases hx : (a,3) ∈ B <;> simp [ha,hx]
  rw [show (∑ p ∈ B, sig₂ L uv he (.inr p) (.inr k)) =
      ∑ p : New, if p ∈ B then sig₂ L uv he (.inr p) (.inr k) else 0 by
      rw [← Finset.sum_filter]; simp]
  rw [Fintype.sum_prod_type]
  simp only [per]
  rw [← Finset.sum_filter]; simp

include uv he in
theorem closed_parts (C : Finset (Old V)) :
    (∑ p ∈ C, signature L p e) = (∑ p ∈ C, halfSig L u e p) + ∑ p ∈ C, halfSig L v e p := by
  let m := fromPointSet C
  have hh : toPointSet m = C := pointSetEquiv.right_inv C
  simpa only [halfAt,hh] using closed_row L e uv he m

variable {q : E} (qe : q ≠ e)
set_option maxHeartbeats 3500000

theorem zero_split (A : Finset (Old V)) (B : Finset New) (hB : B ⊆ stars) :
    (∀ f, ∑ p ∈ A.disjSum B, rows L uv he q qe p f = 0) ↔
      (∀ f, ∑ p ∈ A, openSig L q p f = 0) ∧
      B = if hit (activating (e := e) L u) A = 1 then stars else ∅ := by
  classical
  have ret (f : {f // f ≠ e}) (h : (Sum.inl f : EX e) ≠ opening q qe) :
      (∑ p ∈ A.disjSum B, rows L uv he q qe p ⟨.inl f,h⟩) = ∑ p ∈ A, signature L p f.val := by
    simp only [Finset.sum_disj_sum,rows,sig_preserved,retained_new_zero,Finset.sum_const_zero,add_zero]
  have loc (k : Fin 7) :
      (∑ p ∈ A.disjSum B, rows L uv he q qe p ⟨.inr k,by simp [opening]⟩) =
       (if k = 0 then ∑ p ∈ A, halfSig L u e p else if k = 1 then ∑ p ∈ A, halfSig L v e p else 0) +
        ∑ a ∈ newEnds k, bit B a := by
    rw [Finset.sum_disj_sum]
    change (∑ p ∈ A, sig₂ L uv he (.inl p) (.inr k)) +
      (∑ p ∈ B, sig₂ L uv he (.inr p) (.inr k)) = _
    rw [row_on_stars L uv he B hB]
    congr 1
    by_cases h0 : k = 0
    · subst k; simp [old_on_left]
    · by_cases h1 : k = 1
      · subst k; simp [old_on_right]
      · simp [old_on_internal L uv he _ _ h0 h1,h0,h1]
  let hu : ZMod 2 := hit (activating (e := e) L u) A
  let hv : ZMod 2 := hit (activating (e := e) L v) A
  have Hbit (x y : ZMod 2) : x + y = 0 ↔ x = y := (by decide : ∀ x y : ZMod 2, x+y=0 ↔ x=y) x y
  have Lhs : ∑ p ∈ A, halfSig L u e p = hu := half_as_hit L u A
  have Rhs : ∑ p ∈ A, halfSig L v e p = hv := half_as_hit L v A
  have rows_loc (k : Fin 7) :
      (∑ p ∈ A.disjSum B, rows L uv he q qe p ⟨.inr k,by simp [opening]⟩) =
        (if k = 0 then hu else if k = 1 then hv else 0) + ∑ a ∈ newEnds k, bit B a := by
    rw [loc,Lhs,Rhs]
  have val0 : ∑ a ∈ newEnds 0, bit B a = bit B 0 := by simp [newEnds]
  have val1 : ∑ a ∈ newEnds 1, bit B a = bit B 1 := by simp [newEnds]
  have val2 : ∑ a ∈ newEnds 2, bit B a = bit B 0 + bit B 2 := by simp [newEnds,tips]
  have val4 : ∑ a ∈ newEnds 4, bit B a = bit B 1 + bit B 2 := by simp [newEnds,tips]
  have val6 : ∑ a ∈ newEnds 6, bit B a = bit B 2 + bit B 3 := by simp [newEnds,tips]
  constructor
  · intro zn
    have zz (k : Fin 7) : (if k = 0 then hu else if k = 1 then hv else 0) +
        ∑ a ∈ newEnds k, bit B a = 0 := (rows_loc k).symm.trans (zn ⟨.inr k,by simp [opening]⟩)
    have b0 : hu = bit B 0 := Hbit _ _ |>.mp (by simpa only [val0,if_true] using zz 0)
    have b1 : hv = bit B 1 := Hbit _ _ |>.mp (by simpa [val1] using zz 1)
    have b2 : bit B 0 = bit B 2 := Hbit _ _ |>.mp (by simpa [val2] using zz 2)
    have b4 : bit B 1 = bit B 2 := Hbit _ _ |>.mp (by simpa [val4] using zz 4)
    have b6 : bit B 2 = bit B 3 := Hbit _ _ |>.mp (by simpa [val6] using zz 6)
    have Bsame (i : Fin 4) : bit B i = hu := by
      fin_cases i
      · exact b0.symm
      · exact b4.trans (b2.symm.trans b0.symm)
      · exact b2.symm.trans b0.symm
      · exact b6.symm.trans (b2.symm.trans b0.symm)
    refine ⟨fun f => ?_,?_⟩
    · by_cases fe : f.val = e
      · change (∑ p ∈ A, signature L p f.val) = 0
        rw [fe,closed_parts L uv he,Lhs,Rhs]
        exact (Hbit _ _).mpr (b1.trans (Bsame _)).symm
      · exact (ret ⟨f.val,fe⟩ (fun h => f.property (congrArg Subtype.val (Sum.inl.inj h)))).symm.trans (zn _)
    · ext ⟨i,j⟩
      by_cases j3 : j = 3
      · subst j
        have H : (i,3) ∈ B ↔ hu = 1 := by
          rw [← Bsame i]
          simp [bit]
        by_cases h : hu = 1 <;> simpa [hu,h] using H
      · have hn : (i,j) ∉ B := fun H => j3 ((mem_stars _).mp (hB H))
        by_cases h : hu = 1 <;> simp [hu,h,hn,j3]
  · rintro ⟨zn,rfl⟩ ⟨f,hf⟩
    have hu_eq_hv : hu = hv := (Hbit _ _).mp
      (by rw [← Lhs,← Rhs,← closed_parts L uv he]; exact zn ⟨e,Ne.symm qe⟩)
    cases f with
    | inl k => exact (ret k hf).trans (zn ⟨k.val,fun e => hf (congrArg Sum.inl (Subtype.ext e))⟩)
    | inr k =>
      rw [rows_loc,← hu_eq_hv]
      have hc (i : Fin 4) : bit (if hu = 1 then stars else ∅) i = hu := by
        rcases (by decide : ∀ z : ZMod 2, z=0 ∨ z=1) hu with h|h <;> simp [bit,h]
      change (if k = 0 then hu else if k = 1 then hu else 0) +
        ∑ a ∈ newEnds k, bit (if hu = 1 then stars else ∅) a = 0
      simp only [hc]
      have K : ∀ (k : Fin 7) (z : ZMod 2),
          (if k = 0 then z else if k = 1 then z else 0) + ∑ _a ∈ newEnds k, z = 0 := by decide
      exact K k hu

theorem lifted_circuit (c : LCols (openSig L q)) :
    _root_.M08.V85.Circuit (rows L uv he q qe) (lift (activating (e := e) L u) c.val) := by
  classical
  let D := activating (e := e) L u
  let B := if hit D c.val = 1 then stars else ∅
  change _root_.M08.V85.Circuit (rows L uv he q qe) (c.val.disjSum B)
  have substar : B ⊆ stars := by dsimp only [B]; split <;> simp
  refine ⟨?_,(zero_split L uv he qe c.val B substar).mpr ⟨c.property.2.1,rfl⟩,?_⟩
  · obtain ⟨p,hp⟩ := c.property.1
    exact ⟨.inl p,by simp [hp]⟩
  · intro U hU hUne hz
    have H := Finset.subset_disjSum.mp hU
    have E := (zero_split L uv he qe U.toLeft U.toRight (H.2.trans substar)).mp
      (by simpa only [Finset.toLeft_disjSum_toRight] using hz)
    have ne : U.toLeft.Nonempty := by
      by_contra h
      have n := Finset.not_nonempty_iff_eq_empty.mp h
      have r : U.toRight = ∅ := by simpa [n,hit] using E.2
      rw [← Finset.toLeft_disjSum_toRight (u := U),n,r] at hUne
      simp at hUne
    have eq := c.property.2.2 U.toLeft H.1 ne E.1
    rw [← Finset.toLeft_disjSum_toRight (u := U),eq,E.2,eq]

end TIR3.DiamondCircuits

#print axioms TIR3.DiamondCircuits.zero_split
#print axioms TIR3.DiamondCircuits.lifted_circuit
