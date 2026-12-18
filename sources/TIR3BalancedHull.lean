import TIR3MixtureTransfer
import TIR3NonunitarySupport

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators TIR3.MixtureAlgebra TIR3.MixtureTransfer TIR3.RegionFamily
open TIR3.TreeConvexCover TIR3.TreePartitionExtract TIR3.PartitionCut
open TIR3.IncidenceReduced

namespace TIR3.BalancedHull
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

def BalancedOpt (q : E) (s t : V) (z : LCols (openSig L q) → ℝ) : Prop :=
  LiteralFeasible (openSig L q) z ∧ (∑ c, z c) = (Fintype.card V : ℝ) + 1 ∧
  terminalMass L q s z = 1 ∧ terminalMass L q t z = 1 ∧
  (∀ c, 0 < z c → (∑ r ∈ c.val, halfSig L s q r) = ∑ r ∈ c.val, halfSig L t q r)

def ReducedBalancedOpt (q : E) (s t : V) (z : LCols (openSig L q) → ℝ) : Prop :=
  (∀ c, 0 ≤ z c) ∧
  (∀ p : V × Fin 4, ∑ c, z c * (if p ∈ c.val then 1 else 0) = 1) ∧
  (∀ v j, 1 ≤ ∑ c, z c * (if Odd ((TIR3.IncidenceReduced.row v j) ∩ c.val).card then 1 else 0)) ∧
  (∑ c, z c) = (Fintype.card V : ℝ) + 1 ∧
  terminalMass L q s z = 1 ∧ terminalMass L q t z = 1 ∧
  (∀ c, 0 < z c → (∑ r ∈ c.val, halfSig L s q r) = ∑ r ∈ c.val, halfSig L t q r)

theorem reduce {q : E} {s t : V} {z : LCols (openSig L q) → ℝ}
    (h : BalancedOpt L q s t z) : ReducedBalancedOpt L q s t z := by
  refine ⟨h.1.1,h.1.2.1,?_,h.2⟩
  intro u j
  exact h.1.2.2 (TIR3.IncidenceReduced.row u j) (by rw [row_three]; decide)

theorem is_mixture {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i) (z : LCols (openSig L q) → ℝ) (hz : ReducedBalancedOpt L q s t z) :
    ∃ p : Finset J → ℝ, (∀ A, 0 ≤ p A) ∧ (∑ A, p A) = 1 ∧
      z = expectation M S L q p := by
  classical
  obtain ⟨hpos,hcov,hodd,opt,hs,ht,bal⟩ := hz
  let I := {c : LCols (openSig L q) // 0 < z c}
  letI : DecidableEq I := Classical.decEq I
  let C (i : I) := i.val.val
  let w (i : I) := z i.val
  have circ (i : I) : _root_.M08.V85.Circuit (openSig L q) (C i) := i.val.property
  have nz (i : I) : 0 ≤ w i := i.property.le
  have sub_sum (f : LCols (openSig L q) → ℝ) : (∑ i : I, w i * f i.val) = ∑ c, z c * f c :=
    weightedSupport z hpos f
  have cov (p : V × Fin 4) : (∑ i : I, w i * (if p ∈ C i then 1 else 0)) = 1 :=
    (sub_sum (fun c => if p ∈ c.val then 1 else 0)).trans (hcov p)
  have odd (u : V) (j : Fin 3) : 1 ≤ ∑ i : I, w i *
      (if Odd ((TIR3.IncidenceReduced.row u j) ∩ C i).card then 1 else 0) := by
    exact (sub_sum (fun c => if Odd ((TIR3.IncidenceReduced.row u j) ∩ c.val).card then 1 else 0)).symm ▸
      hodd u j
  have W : mass L C w s q = 1 :=
    (sub_sum (fun c => active L s q c.val)).trans hs
  have obj : (∑ i : I, w i) = (Fintype.card V : ℝ) + 1 := by
    simpa only [mul_one] using (sub_sum (fun _ => 1)).trans (by simpa only [mul_one] using opt)
  have hB (i : I) : (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p :=
    bal i.val i.property
  have inj : Function.Injective C := fun a b e => Subtype.ext (Subtype.ext e)
  obtain ⟨R,p,good,cols,mix,_,unitLaw⟩ := TIR3.PhysicalTreeMixture.mixture L C w q s t st hq bc
    circ hB nz cov odd W obj M S complete ho inj
  let pp := push p (cutSet M S R)
  have ppn (A : Finset J) : 0 ≤ pp A := Finset.sum_nonneg (fun P _ => by
    change 0 ≤ (if cutSet M S R P = A then p P else 0)
    split <;> simp [mix.1])
  have pp1 : ∑ A, pp A = 1 := (push_total p (cutSet M S R)).trans mix.2.2.1
  let f := expectation M S L q pp
  have F : BalancedOpt L q s t f := expectation_optimum M S L st hq bc ho pp ppn pp1
  have law (i : I) : (∑ P : Finset I,
      if occursUnit M S L (split M S R P) i.val.val then p P else 0) =
        if (∃ c, R i c) then z i.val else 0 := by
    refine Eq.trans ?_ (unitLaw i)
    apply Finset.sum_congr rfl
    intro P _
    apply if_congr
    · exact Iff.rfl
    · rfl
    · rfl
  have units (c : LCols (openSig L q)) (U : Unit c.val) : f c = z c :=
    unit_agrees M S L ⟨st,q,hq⟩ bc ho z (d := inferInstanceAs (DecidableEq I)) hpos R p mix (fun i => good i i.property)
      (fun P hp i hi => (cols P hp i hi).2) law c U
  have same (r : V × Fin 4) : (∑ c, f c * (if r ∈ c.val then 1 else 0)) =
      ∑ c, z c * (if r ∈ c.val then 1 else 0) :=
    (F.1.2.1 r).trans (hcov r).symm
  have sup (c : LCols (openSig L q)) (ne : f c ≠ z c) :
      (∃ a, c.val = TIR3.NonunitaryMasks.residual M L a) ∨ ∃ v, c.val = toPointSet (singleTrio v) := by
    have U : ¬ Unit c.val := fun H => ne (units c H)
    rcases (hpos c).eq_or_lt with h|h
    · have hp : 0 < f c := lt_of_le_of_ne (F.1.1 c) (fun ez => ne (ez.symm.trans h))
      have E : ∃ A : Finset J, occurs M S L (· ∈ A) c.val := by
        apply Classical.byContradiction
        intro n
        have Z (A : Finset J) : indicator M S L q (· ∈ A) c = 0 :=
          if_neg (fun H => n ⟨A,H⟩)
        have zz : f c = 0 := by simp [f,expectation,Z]
        exact (lt_irrefl 0) (zz ▸ hp)
      obtain ⟨A,hA⟩ := E
      rcases occurs_shapes M S L (· ∈ A) hA with ⟨k,hk⟩|⟨a,_,ha⟩|⟨v,_,hv⟩
      · exact (U (hk ▸ unit_inl M S L (· ∈ A) k)).elim
      · exact .inl ⟨a,ha⟩
      · exact .inr ⟨v,hv⟩
    · exact TIR3.NonunitarySupport.original L C w q s t st hq bc circ hB nz cov odd
        W obj M complete (⟨c,h⟩ : I) h U
  exact ⟨pp,ppn,pp1,(TIR3.RemainderUniqueness.unique M L Subtype.val Subtype.val_injective f z same sup).symm⟩

theorem iff_cut_hull {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i) (z : LCols (openSig L q) → ℝ) :
    BalancedOpt L q s t z ↔
      ∃ p : Finset J → ℝ, (∀ A, 0 ≤ p A) ∧ (∑ A, p A) = 1 ∧
        z = expectation M S L q p := by
  constructor
  · exact fun h => is_mixture M S L st hq bc complete ho z (reduce L h)
  · rintro ⟨p,hp,total,rfl⟩
    exact expectation_optimum M S L st hq bc ho p hp total

theorem iff_cut_hull_reduced {s t : V} {q : E} (st : s ≠ t) (hq : G.ends q = {s,t})
    (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i) (z : LCols (openSig L q) → ℝ) :
    ReducedBalancedOpt L q s t z ↔
      ∃ p : Finset J → ℝ, (∀ A, 0 ≤ p A) ∧ (∑ A, p A) = 1 ∧
        z = expectation M S L q p := by
  constructor
  · exact is_mixture M S L st hq bc complete ho z
  · rintro ⟨p,hp,total,rfl⟩
    exact reduce L (expectation_optimum M S L st hq bc ho p hp total)

end TIR3.BalancedHull

#print axioms TIR3.BalancedHull.iff_cut_hull

#print axioms TIR3.BalancedHull.iff_cut_hull_reduced
