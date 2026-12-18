import TIR3DiamondCatalogue
import TIR3DiamondLPCore

open scoped Classical BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge TIR2.M08.V88 TIR2.V87.AM13
open TIR3.DiamondGraph TIR3.DiamondParity TIR3.DiamondSignatures TIR3.DiamondCircuits
open TIR3.DiamondCatalogue TIR3.DiamondLPCore
namespace TIR3.DiamondPhysicalLP
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {e : E} {u v : V} (L : Labelling G)
variable (uv : u ≠ v) (he : G.ends e = {u,v})
variable {q : E} (qe : q ≠ e)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000

def support₂ (c : Catalog L uv he qe) : Finset (Old V ⊕ New) := tag.finsetCongr.symm c.val

@[simp] theorem support_map (c : Catalog L uv he qe) : (support₂ L uv he qe c).map tag.toEmbedding = c.val :=
  tag.finsetCongr.apply_symm_apply c.val

@[simp] theorem support_mem (c : Catalog L uv he qe) (p : Old V ⊕ New) :
    p ∈ support₂ L uv he qe c ↔ tag p ∈ c.val := by
  have H : tag.toEmbedding p ∈ (support₂ L uv he qe c).map tag.toEmbedding ↔ p ∈ support₂ L uv he qe c := by
    constructor
    · intro h
      obtain ⟨x,hx,eq⟩ := Finset.mem_map.mp h
      exact (tag.injective eq) ▸ hx
    · intro h
      exact Finset.mem_map.mpr ⟨p,h,rfl⟩
  rw [support_map] at H
  exact H.symm

theorem support_left (c : LCols (openSig L q)) :
    support₂ L uv he qe (index L uv he qe (.inl c)) = lift (activating (e := e) L u) c.val :=
  tag.finsetCongr.symm_apply_apply _

theorem support_right (a : Fin 4) :
    support₂ L uv he qe (index L uv he qe (.inr a)) = (∅ : Finset (Old V)).disjSum (TIR3.DiamondParity.trio a) :=
  tag.finsetCongr.symm_apply_apply _

theorem support_odd (c : Catalog L uv he qe) (H : Finset (Old V ⊕ New)) :
    Odd ((H ∩ support₂ L uv he qe c).card) ↔ Odd (((H.map tag.toEmbedding) ∩ c.val).card) := by
  have E := Finset.card_map tag.toEmbedding (s := H ∩ support₂ L uv he qe c)
  rw [Finset.map_inter,support_map] at E
  rw [E]

theorem feasible_iff (w : Catalog L uv he qe → ℝ) :
    Feasible (support₂ L uv he qe) w ↔ LiteralFeasible (openSig (L₂ L uv he) (opening q qe)) w := by
  constructor
  · rintro ⟨nw,cv,od⟩
    refine ⟨nw,fun p => ?_,fun H oddH => ?_⟩
    · have h := cv (tag.symm p)
      simpa using h
    · let K := tag.finsetCongr.symm H
      have kh : K.map tag.toEmbedding = H := tag.finsetCongr.apply_symm_apply H
      have ko : Odd K.card := by rw [← Finset.card_map tag.toEmbedding,kh]; exact oddH
      have A := od K ko
      have eq (c : Catalog L uv he qe) : Odd ((K ∩ support₂ L uv he qe c).card) ↔ Odd ((H ∩ c.val).card) := by
        rw [← kh] at oddH
        rw [support_odd,kh]
      simpa only [eq] using A
  · rintro ⟨nw,cv,od⟩
    exact ⟨nw,fun p => by simpa using cv (tag p),fun H h => by
      have f := od (H.map tag.toEmbedding) (by simpa using h)
      simpa only [← support_odd] using f⟩

noncomputable def liftWeights (z : LCols (openSig L q) → ℝ) : Catalog L uv he qe → ℝ :=
  push (index L uv he qe) z

noncomputable def activeAt {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Network V E} (L : Labelling G) (q e : E) (u : V) (z : LCols (openSig L q) → ℝ) : ℝ :=
  ∑ c, z c * (if (∑ p ∈ c.val, halfSig L u e p) = 1 then 1 else 0)

theorem lift_feasible_physical (z : LCols (openSig L q) → ℝ) (hz : LiteralFeasible (openSig L q) z)
    (hm : activeAt L q e u z = 1) :
    LiteralFeasible (openSig (L₂ L uv he) (opening q qe)) (liftWeights L uv he qe z) := by
  apply (feasible_iff L uv he qe _).mp
  apply lift_feasible Subtype.val _ _ _ (support_left L uv he qe) (support_right L uv he qe) z hz
  · rw [activating_three L (by simp [he])]
    decide
  · simpa only [activeAt,half_as_hit] using hm

theorem affine_weights (z w : LCols (openSig L q) → ℝ) (r : ℝ) :
    liftWeights L uv he qe (r • z + (1-r) • w) =
      r • liftWeights L uv he qe z + (1-r) • liftWeights L uv he qe w := by
  classical
  funext j
  let I := index L uv he qe
  change push I (r • z + (1-r) • w) j = r * push I z j + (1-r) * push I w j
  by_cases h : j ∈ Set.range I
  · obtain ⟨k,rfl⟩ := h
    cases k <;> simp [push_in] <;> ring
  · have g (x : LCols (openSig L q) → ℝ) := push_supported I x j h
    simp only [g,mul_zero,add_zero]

theorem terminal_pull (w : V) (z : Catalog L uv he qe → ℝ)
    (hs : Supported (index L uv he qe) z) :
    terminalMass (L₂ L uv he) (opening q qe) (.inl w) z =
      terminalMass L q w (fun c => z (index L uv he qe (.inl c))) := by
  classical
  unfold terminalMass
  rw [sum_supported _ _ hs,Fintype.sum_sum_type]
  have H (C : Finset (Old V)) (B : Finset New) :
      (∑ p ∈ (C.disjSum B).map tag.toEmbedding, halfSig (L₂ L uv he) (.inl w) (opening q qe) p) =
        ∑ p ∈ C, halfSig L w q p := by
    rw [Finset.sum_map,Finset.sum_disj_sum]
    simp only [opening,Equiv.toEmbedding_apply,terminal_preserved L uv he qe,
      terminal_new_zero L uv he qe,Finset.sum_const_zero,add_zero]
  have X (i : LCols (openSig L q)) :
      (∑ p ∈ (index L uv he qe (.inl i)).val, halfSig (L₂ L uv he) (.inl w) (opening q qe) p) =
        ∑ p ∈ i.val, halfSig L w q p :=
    H _ _
  have Y (a : Fin 4) :
      (∑ p ∈ (index L uv he qe (.inr a)).val, halfSig (L₂ L uv he) (.inl w) (opening q qe) p) = 0 :=
    (H _ _).trans (by simp)
  simp [X,Y,show (0:ZMod 2) ≠ 1 by decide]

theorem terminal_lift (w : V) (z : LCols (openSig L q) → ℝ) :
    terminalMass (L₂ L uv he) (opening q qe) (.inl w) (liftWeights L uv he qe z) =
      terminalMass L q w z := by
  have h := terminal_pull L uv he qe w (liftWeights L uv he qe z) (push_supported _ _)
  simpa only [liftWeights,push_in,Sum.elim_inl] using h

theorem objective_lift (z : LCols (openSig L q) → ℝ) :
    (∑ c, liftWeights L uv he qe z c) = (∑ c, z c) + 4 :=
  objective (index L uv he qe) z

theorem denominator_lift (z : LCols (openSig L q) → ℝ) (n : ℕ) :
    denominator (liftWeights L uv he qe z) n ↔ denominator z n :=
  denominator_iff (index L uv he qe) z n

theorem lift_extreme_physical (z : LCols (openSig L q) → ℝ) (hz : Extreme Subtype.val z)
    (hm : activeAt L q e u z = 1) :
    Extreme Subtype.val (liftWeights L uv he qe z) := by
  have hD : Odd (activating (e := e) L u).card := by
    rw [activating_three L (by simp [he])]
    decide
  have h := lift_extreme Subtype.val _ _ _ (support_left L uv he qe) (support_right L uv he qe) z hz hD
    (by simpa only [activeAt,half_as_hit] using hm)
  refine ⟨(feasible_iff L uv he qe _).mp h.1,?_⟩
  intro x y a ap a1 xf yf xy
  exact h.2 x y a ap a1 ((feasible_iff L uv he qe x).mpr xf) ((feasible_iff L uv he qe y).mpr yf) xy

end TIR3.DiamondPhysicalLP

#print axioms TIR3.DiamondPhysicalLP.affine_weights
#print axioms TIR3.DiamondPhysicalLP.lift_feasible_physical
#print axioms TIR3.DiamondPhysicalLP.terminal_lift
#print axioms TIR3.DiamondPhysicalLP.lift_extreme_physical
