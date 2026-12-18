import TIR3CutIndicators
import Mathlib.Analysis.Convex.Extreme

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators

namespace TIR3.CutVertices
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

theorem residual_iff (A : J → Prop) [DecidablePred A] (a : J) :
    occurs M S L A (TIR3.NonunitaryMasks.residual M L a) ↔ A a := by
  constructor
  · intro h
    rcases occurs_shapes M S L A h with ⟨k,hk⟩|⟨i,hi,eq⟩|⟨v,hv,eq⟩
    · exact (residual_not_unit M L a (hk ▸ unit_inl M S L A k)).elim
    · have hL : (M.left a,3) ∈ TIR3.NonunitaryMasks.residual M L a :=
        (TIR3.NonunitaryMasks.residual_star M L a _).mpr (.inl rfl)
      have e := (TIR3.NonunitaryMasks.residual_star M L i _).mp (eq ▸ hL)
      exact (M.disjoint i a (M.left a) e (.inl rfl)) ▸ hi
    · have hL : (M.left a,3) ∈ TIR3.NonunitaryMasks.residual M L a :=
        (TIR3.NonunitaryMasks.residual_star M L a _).mpr (.inl rfl)
      exact (((TIR3.NonunitaryMasks.trio_points v (M.left a) 3).mp (eq ▸ hL)).2 rfl).elim
  · intro h
    let j : {i // A i} := ⟨a,h⟩
    refine ⟨.inr (.inl j),?_⟩
    exact TIR3.NonunitaryMasks.residual_transport (restrictSpec M A) L M j a (fun _ => Iff.rfl)

theorem trio_iff (A : J → Prop) [DecidablePred A] (v : V) :
    occurs M S L A (toPointSet (singleTrio v)) ↔ ∀ a, A a → ¬ Endpoint M a v := by
  constructor
  · intro h
    rcases occurs_shapes M S L A h with ⟨k,hk⟩|⟨a,ha,eq⟩|⟨w,hw,eq⟩
    · exact (trio_not_unit v (hk ▸ unit_inl M S L A k)).elim
    · have hL : (M.left a,3) ∈ TIR3.NonunitaryMasks.residual M L a :=
        (TIR3.NonunitaryMasks.residual_star M L a _).mpr (.inl rfl)
      exact (((TIR3.NonunitaryMasks.trio_points v (M.left a) 3).mp (eq.symm ▸ hL)).2 rfl).elim
    · have hv : (v,0) ∈ toPointSet (singleTrio v) :=
        (TIR3.NonunitaryMasks.trio_points v v 0).mpr ⟨rfl,by decide⟩
      have e := ((TIR3.NonunitaryMasks.trio_points w v 0).mp (eq ▸ hv)).1
      exact e.symm ▸ hw
  · intro h
    let B := restrictLabels M S A
    let u : TrioIndex (restrictSpec M A) := ⟨v,fun a => h a.val a.property⟩
    exact ⟨.inr (.inr u),congrArg toPointSet (TIR3.NonunitaryMasks.trio_mask v)⟩

theorem indicator_injective {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (ho : ∀ i, ¬ Ends (M := M) s t i) :
    Function.Injective (fun A : Finset J => indicator M S L q (· ∈ A)) := by
  classical
  intro A B eq
  ext a
  let N := fromLabelling L
  have circ : _root_.M08.V85.Circuit (openSig L q) (TIR3.NonunitaryMasks.residual M L a) := by
    have H := (pointCircuit_equiv N hq _).mpr (pointCircuit_of_open N
      (allColumn_minimal_after_open (L := S) N (netSym (G := G)) (netIrr (G := G))
        (cubic_numbering N) bc (show Adjacent G s t from ⟨st,q,hq⟩) ho (.inr (.inl a))))
    rw [show numberedLabelling N = L from labelling_roundtrip L] at H
    have E (m : V → Mask) : points m = toPointSet m := by
      ext ⟨v,j⟩
      rw [points_iff,mem_toPointSet]
      exact (by decide : ∀ (a : Mask) (k : Fin 4), hasPoint a k = true ↔ selected a k = true) _ _
    rw [E] at H
    exact H
  let c : LCols (openSig L q) := ⟨_,circ⟩
  have E := congrFun eq c
  simp only [indicator,c,residual_iff] at E
  constructor <;> intro H <;> by_contra hn
  · rw [if_pos H,if_neg hn] at E; norm_num at E
  · rw [if_pos H,if_neg hn] at E; norm_num at E

theorem extreme_range {I K : Type*} (f : K → I → ℝ)
    (binary : ∀ k i, f k i = 0 ∨ f k i = 1) :
    (convexHull ℝ (Set.range f)).extremePoints ℝ = Set.range f := by
  apply Set.Subset.antisymm (extremePoints_convexHull_subset (𝕜 := ℝ))
  have sub : convexHull ℝ (Set.range f) ⊆ Set.univ.pi (fun _ : I => Set.Icc (0 : ℝ) 1) := by
    apply convexHull_min
    · rintro _ ⟨k,rfl⟩
      simp only [Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc]
      intro i
      rcases binary k i with h|h <;> simp [h]
    · exact convex_pi (fun i _ => convex_Icc _ _)
  rintro _ ⟨k,rfl⟩
  apply mem_extremePoints_iff_left.mpr
  refine ⟨subset_convexHull ℝ _ ⟨k,rfl⟩,?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,ab,he⟩
  funext i
  have xB := (Set.mem_pi.mp (sub hx)) i (Set.mem_univ i)
  have yB := (Set.mem_pi.mp (sub hy)) i (Set.mem_univ i)
  change 0 ≤ x i ∧ x i ≤ 1 at xB
  change 0 ≤ y i ∧ y i ≤ 1 at yB
  have H := congrFun he i
  change a * x i + b * y i = f k i at H
  rcases binary k i with h|h
  · rw [h] at H ⊢
    have p := mul_nonneg hb.le yB.1
    by_contra ne
    have xx : 0 < x i := lt_of_le_of_ne xB.1 (Ne.symm ne)
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha xx) p)) H
  · rw [h] at H ⊢
    by_contra ne
    have xx : x i < 1 := lt_of_le_of_ne xB.2 ne
    have a' := mul_lt_mul_of_pos_left xx ha
    have b' := mul_le_mul_of_nonneg_left yB.2 hb.le
    linarith

theorem vertex_count {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (ho : ∀ i, ¬ Ends (M := M) s t i) :
    Nat.card ((convexHull ℝ (Set.range (fun A : Finset J =>
      indicator M S L q (· ∈ A)))).extremePoints ℝ) = 2 ^ Fintype.card J := by
  have H := extreme_range (fun A : Finset J => indicator M S L q (· ∈ A))
    (fun A c => by dsimp only [indicator]; split <;> simp)
  rw [H]
  let e := Equiv.ofInjective _ (indicator_injective M S L st hq bc ho)
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_finset]

end TIR3.CutVertices
#print axioms TIR3.CutVertices.vertex_count

#print axioms TIR3.CutVertices.trio_iff
