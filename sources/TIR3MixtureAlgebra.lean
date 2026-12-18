import TIR3CutIndicators

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators

namespace TIR3.MixtureAlgebra
variable {V E J K : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] [Fintype K] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

noncomputable def expectation (q : E) (p : Finset J → ℝ) (c : LCols (openSig L q)) : ℝ :=
  ∑ A : Finset J, p A * indicator M S L q (· ∈ A) c

noncomputable def push (p : K → ℝ) (A : K → Finset J) (B : Finset J) : ℝ :=
  ∑ k, if A k = B then p k else 0

theorem push_sum (p : K → ℝ) (A : K → Finset J) (f : Finset J → ℝ) :
    (∑ B, push p A B * f B) = ∑ k, p k * f (A k) := by
  unfold push
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [Finset.sum_ite_eq']

theorem push_total (p : K → ℝ) (A : K → Finset J) :
    (∑ B, push p A B) = ∑ k, p k := by
  simpa using push_sum p A (fun _ => 1)

theorem weightedSupport {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f : I → ℝ) :
    (∑ i : {i // 0 < w i}, w i.val * f i.val) = ∑ i, w i * f i := by
  rw [← Finset.sum_subtype (p := fun i => 0 < w i) (Finset.univ.filter (fun i => 0 < w i))
    (by simp) (fun i => w i * f i)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with h|h
  · simp [← h]
  · simp [h]

theorem expectation_sum {q : E} (p : Finset J → ℝ) (f : LCols (openSig L q) → ℝ) :
    (∑ c, expectation M S L q p c * f c) =
      ∑ A, p A * (∑ c, indicator M S L q (· ∈ A) c * f c) := by
  simp only [expectation,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem expectation_optimum {s t : V} {q : E}
    (st : s ≠ t) (he : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (ho : ∀ i, ¬ Ends (M := M) s t i) (p : Finset J → ℝ) (hp : ∀ A, 0 ≤ p A)
    (total : ∑ A, p A = 1) :
    let f := expectation M S L q p
    LiteralFeasible (openSig L q) f ∧ (∑ c, f c) = (Fintype.card V : ℝ) + 1 ∧
      terminalMass L q s f = 1 ∧ terminalMass L q t f = 1 ∧
      (∀ c, 0 < f c → (∑ r ∈ c.val, halfSig L s q r) = ∑ r ∈ c.val, halfSig L t q r) := by
  dsimp only
  have H (A : Finset J) := complete_indicator M S L A st he bc ho
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro c
    exact Finset.sum_nonneg (fun A _ => mul_nonneg (hp A) ((H A).1.1 c))
  · intro u
    rw [expectation_sum]
    simp only [(fun A => (H A).1.2.1 u),mul_one,total]
  · intro U u
    rw [expectation_sum]
    apply le_of_eq_of_le total.symm
    exact Finset.sum_le_sum (fun A _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ((H A).1.2.2 U u) (hp A))
  · have K := expectation_sum M S L p (fun (_ : LCols (openSig L q)) => 1)
    simp only [mul_one] at K
    rw [K]
    simp_rw [(fun A => (H A).2.1),← Finset.sum_mul,total,one_mul]
  · unfold terminalMass
    rw [expectation_sum]
    have e (A : Finset J) := (H A).2.2.1
    unfold terminalMass at e
    simp only [e,mul_one,total]
  · unfold terminalMass
    rw [expectation_sum]
    have e (A : Finset J) := (H A).2.2.2.1
    unfold terminalMass at e
    simp only [e,mul_one,total]
  · intro c h
    apply Classical.byContradiction
    intro hn
    have e (A : Finset J) : indicator M S L q (· ∈ A) c = 0 := by
      apply le_antisymm _ ((H A).1.1 c)
      exact le_of_not_gt (fun hp => hn ((H A).2.2.2.2 c hp))
    exact (lt_irrefl (0 : ℝ)) (by simpa only [expectation,e,mul_zero,Finset.sum_const_zero] using h)

end TIR3.MixtureAlgebra

#print axioms TIR3.MixtureAlgebra.expectation_optimum
#print axioms TIR3.MixtureAlgebra.push_sum
