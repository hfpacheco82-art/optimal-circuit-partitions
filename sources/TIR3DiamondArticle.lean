import TIR3DiamondActive

open scoped Classical BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge TIR2.M08.V88 TIR2.V87.AM13
open TIR3.DiamondGraph TIR3.DiamondParity TIR3.DiamondSignatures TIR3.DiamondCircuits
open TIR3.DiamondCatalogue TIR3.DiamondLPCore TIR3.DiamondPhysicalLP TIR3.DiamondActive
namespace TIR3.DiamondArticle
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

def FullFeasible (q : E) (s t : V) (z : LCols (openSig L q) → ℝ) : Prop :=
  LiteralFeasible (openSig L q) z ∧ terminalMass L q s z = 1 ∧ terminalMass L q t z = 1

def FullExtreme (q : E) (s t : V) (z : LCols (openSig L q) → ℝ) : Prop :=
  FullFeasible L q s t z ∧ ∀ x y : LCols (openSig L q) → ℝ, ∀ a : ℝ, 0 < a → a < 1 →
    FullFeasible L q s t x → FullFeasible L q s t y →
    (∀ i, z i = a * x i + (1-a) * y i) → x = z ∧ y = z

def FullOptimal (q : E) (s t : V) (z : LCols (openSig L q) → ℝ) : Prop :=
  FullFeasible L q s t z ∧ ∀ w, FullFeasible L q s t w → (∑ c, w c) ≤ ∑ c, z c

variable {e : E} {u v : V} (uv : u ≠ v) (he : G.ends e = {u,v})
variable {q : E} (qe : q ≠ e) {s t : V}

theorem full_lift (z : LCols (openSig L q) → ℝ) (hz : FullFeasible L q s t z)
    (hm : activeAt L q e u z = 1) :
    FullFeasible (L₂ L uv he) (opening q qe) (.inl s) (.inl t) (liftWeights L uv he qe z) :=
  ⟨lift_feasible_physical L uv he qe z hz.1 hm,(terminal_lift L uv he qe s z).trans hz.2.1,
    (terminal_lift L uv he qe t z).trans hz.2.2⟩

theorem full_lift_extreme (z : LCols (openSig L q) → ℝ) (hz : FullExtreme L q s t z)
    (hm : activeAt L q e u z = 1) :
    FullExtreme (L₂ L uv he) (opening q qe) (.inl s) (.inl t) (liftWeights L uv he qe z) := by
  refine ⟨full_lift L uv he qe z hz.1 hm,?_⟩
  intro x y a ap a1 xf yf xy
  let A (w : LCols (openSig L q) → ℝ) := terminalMass L q s w = 1 ∧ terminalMass L q t w = 1
  let B (w : Catalog L uv he qe → ℝ) :=
    terminalMass (L₂ L uv he) (opening q qe) (.inl s) w = 1 ∧
      terminalMass (L₂ L uv he) (opening q qe) (.inl t) w = 1
  have pull (w : Catalog L uv he qe → ℝ) (h : Supported (index L uv he qe) w) (b : B w) :
      A (fun c => w (index L uv he qe (.inl c))) :=
    ⟨(terminal_pull L uv he qe s w h).symm.trans b.1,(terminal_pull L uv he qe t w h).symm.trans b.2⟩
  exact lift_extreme_on Subtype.val _ _ _ (support_left L uv he qe) (support_right L uv he qe) A B pull
    z hz.1.1 (fun f g a h h' p p' fa ga xy => hz.2 f g a h h' ⟨p,fa⟩ ⟨p',ga⟩ xy)
    x y a ap a1 ((feasible_iff L uv he qe _).mpr xf.1) ((feasible_iff L uv he qe _).mpr yf.1) xf.2 yf.2 xy

theorem optimal_lift {s t : V} (st : s ≠ t) (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (z : LCols (openSig L q) → ℝ) (hz : FullOptimal L q s t z) (hm : activeAt L q e u z = 1) :
    FullOptimal (L₂ L uv he) (opening q qe) (.inl s) (.inl t) (liftWeights L uv he qe z) := by
  have H := arbitrary_labelling_optimum L q st hq bc
  obtain ⟨w,wf,ws,wt,total⟩ := H.2
  have exact_z : (∑ c, z c) = (Fintype.card V : ℝ) + 1 :=
    le_antisymm (H.1 z hz.1.1 hz.1.2.1 hz.1.2.2) (total ▸ hz.2 w ⟨wf,ws,wt⟩)
  have bc₂ := TIR3.DiamondConnected.expanded_biconnected L uv he bc
  have st₂ : (Sum.inl s : VX V) ≠ Sum.inl t := fun H => st (Sum.inl.inj H)
  have hq₂ := opening_end L uv he qe hq
  have K := (arbitrary_labelling_optimum (L₂ L uv he) (opening q qe) st₂ hq₂ bc₂).1
  refine ⟨full_lift L uv he qe z hz.1 hm,fun w hw => ?_⟩
  rw [objective_lift,exact_z]
  have bound := K w hw.1 hw.2.1 hw.2.2
  rw [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at bound
  linarith

theorem proposition_10_2 (st : s ≠ t) (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (z : LCols (openSig L q) → ℝ) (hz : FullOptimal L q s t z) (hm : activeAt L q e u z = 1) :
    let wz := liftWeights L uv he qe z
    FullOptimal (L₂ L uv he) (opening q qe) (.inl s) (.inl t) wz ∧
    (FullExtreme L q s t z → FullExtreme (L₂ L uv he) (opening q qe) (.inl s) (.inl t) wz) ∧
    ((∑ c, wz c) = (∑ c, z c) + 4) ∧
    (∀ n, denominator wz n ↔ denominator z n) ∧
    activeAt (L₂ L uv he) (opening q qe) (internal e) (.inr 2) wz = 1 :=
  ⟨optimal_lift L uv he qe st hq bc z hz hm,fun H => full_lift_extreme L uv he qe z H hm,
    objective_lift L uv he qe z,denominator_lift L uv he qe z,(active_lift L uv he qe z).trans hm⟩

end TIR3.DiamondArticle

#print axioms TIR3.DiamondArticle.full_lift_extreme
#print axioms TIR3.DiamondArticle.proposition_10_2
