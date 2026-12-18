import Mathlib.Analysis.Convex.Extreme
import TIR3LiteralBlockSupport

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge TIR2.M08.V88 TIR2.V87.AM13
open TIR3.DiamondSignatures TIR3.DiamondArticle
namespace TIR3.Support
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (q : E)
set_option maxHeartbeats 1600000

abbrev Catalog := LCols (openSig L q)
abbrev Positive (z : Catalog L q → ℝ) := {c : Catalog L q // 0 < z c}

def columns (z : Catalog L q → ℝ) (c : Positive L q z) : (V × Fin 4) → F := char c.val.val

def termini (s t : V) (b : Bool) : (V × Fin 4) → F := halfSig L (if b then t else s) q

open Classical in
def unrestrict (z : Catalog L q → ℝ) (w : Positive L q z → ℝ) (c : Catalog L q) : ℝ :=
  if h : 0 < z c then w ⟨c,h⟩ else 0

theorem term_odd {s t : V} (hs : s ∈ G.ends q) (ht : t ∈ G.ends q) (b : Bool) :
    maskParity (termini L q s t b) = 1 := by
  let u := if b then t else s
  have hu : u ∈ G.ends q := by cases b <;> assumption
  have hc : halfSig L u q = char (activating (e := q) L u) := by
    ext p
    have H : ∀ c : F, c = (if c = 1 then 1 else 0) := by decide
    simpa [char,activating] using H (halfSig L u q p)
  change maskParity (halfSig L u q) = _
  rw [hc, mask_odd, activating_three L hu]
  decide

theorem weighted_sum (z : Catalog L q → ℝ) (w : Positive L q z → ℝ)
    (P : Catalog L q → Prop) [DecidablePred P] :
    (∑ c, unrestrict L q z w c * (if P c then 1 else 0)) =
      ∑ c : Positive L q z, if P c.val then w c else 0 := by
  classical
  let f (c : Catalog L q) := if P c then unrestrict L q z w c else 0
  trans ∑ c ∈ Finset.univ.filter (fun c => 0 < z c), f c
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hp : 0 < z c <;> by_cases h : P c <;> simp [f,unrestrict,hp,h]
  · rw [Finset.sum_subtype (p := fun c => 0 < z c) _ (fun _ => by simp) f]
    apply Finset.sum_congr rfl
    intro c _
    simp [f,unrestrict,c.2]

theorem literal_iff (z : Catalog L q → ℝ) (s t : V) (w : Positive L q z → ℝ) :
    FullFeasible L q s t (unrestrict L q z w) ↔ GlobalFeasible (columns L q z) (termini L q s t) w := by
  classical
  have cv (p : V × Fin 4) :
      (∑ c : Catalog L q, unrestrict L q z w c * (if p ∈ c.val then 1 else 0)) =
       cost w (fun i => columns L q z i p) := by
    rw [weighted_sum]
    unfold cost
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p ∈ i.val.val <;> simp [columns,char,h]
  have oddSum (H : Finset (V × Fin 4)) :
      (∑ c : Catalog L q, unrestrict L q z w c * (if Odd (H ∩ c.val).card then 1 else 0)) =
        cost w (trace (columns L q z) (char H)) := by
    rw [weighted_sum]
    unfold cost
    apply Finset.sum_congr rfl
    intro i _
    have ht := trace_odd (fun c : Positive L q z => c.val.val) H i
    change (if Odd (H ∩ i.val.val).card then w i else 0) =
      (if trace (columns L q z) (char H) i = 1 then w i else 0)
    have he : trace (columns L q z) (char H) i = 1 ↔ Odd (H ∩ i.val.val).card := ht
    by_cases h : Odd (H ∩ i.val.val).card
    · simp [h, he.mpr h]
    · have hh : trace (columns L q z) (char H) i ≠ 1 := fun h1 => h (he.mp h1)
      simp only [if_neg h, if_neg hh]
  have tm (b : Bool) :
      terminalMass L q (if b then t else s) (unrestrict L q z w) =
        cost w (trace (columns L q z) (termini L q s t b)) := by
    rw [terminalMass,weighted_sum]
    unfold cost
    apply Finset.sum_congr rfl
    intro i _
    have he : trace (columns L q z) (termini L q s t b) i =
        ∑ p ∈ i.val.val, halfSig L (if b then t else s) q p :=
      trace_char (fun c : Positive L q z => c.val.val) _ i
    rw [he]
  constructor
  · rintro ⟨⟨hn, hc, ho⟩, hs, ht⟩
    refine ⟨fun c => ?_,fun p => (cv p).symm.trans (hc p), ?_, ?_⟩
    · simpa [unrestrict,c.2] using hn c
    · intro H hH
      obtain ⟨S,rfl⟩ := mask_surj H
      exact (oddSum S) ▸ ho S ((mask_odd S).1 hH)
    · intro b
      rw [← tm b]
      cases b <;> assumption
  · rintro ⟨hn,hc,ho,ht⟩
    refine ⟨⟨fun c => ?_, fun p => (cv p).trans (hc p),fun H hH => ?_⟩, ?_, ?_⟩
    · by_cases hp : 0 < z c
      · simpa [unrestrict,hp] using hn ⟨c,hp⟩
      · simp [unrestrict,hp]
    · rw [oddSum]
      exact ho _ ((mask_odd H).2 hH)
    · exact (tm false).trans (ht false)
    · exact (tm true).trans (ht true)

theorem original_eq_unrestrict (z : Catalog L q → ℝ) (h : ∀ c, 0 ≤ z c) :
    unrestrict L q z (fun c => z c) = z := by
  funext c
  by_cases hp : 0 < z c
  · simp [unrestrict,hp]
  · simp [unrestrict,hp, le_antisymm (le_of_not_gt hp) (h c)]

theorem positive_support_extreme {z : Catalog L q → ℝ} {s t : V} (hz : FullExtreme L q s t z) :
    (fun c : Positive L q z => z c) ∈
      ({w | GlobalFeasible (columns L q z) (termini L q s t) w} :
        Set (Positive L q z → ℝ)).extremePoints ℝ := by
  have he := original_eq_unrestrict L q z hz.1.1.1
  refine ⟨(literal_iff L q z s t _).1 (he.symm ▸ hz.1),?_⟩
  intro x hx y hy hxy
  obtain ⟨a,b,ha,hb,hab,H⟩ := hxy
  have hcombine : ∀ i, z i = a * unrestrict L q z x i + (1-a) * unrestrict L q z y i := by
    intro i
    classical
    by_cases hi : 0 < z i
    · have h := congrFun H (⟨i,hi⟩ : Positive L q z)
      change a*x ⟨i,hi⟩ + b*y ⟨i,hi⟩ = z i at h
      rw [show 1-a = b by linarith]
      simpa [unrestrict,hi] using h.symm
    · simp [unrestrict,hi, le_antisymm (le_of_not_gt hi) (hz.1.1.1 i)]
  obtain ⟨hx',hy'⟩ := hz.2 _ _ a ha (by linarith)
      ((literal_iff L q z s t _).2 hx) ((literal_iff L q z s t _).2 hy) hcombine
  constructor <;> funext i
  · simpa [unrestrict,i.2] using congrFun hx' i.val
  · simpa [unrestrict,i.2] using congrFun hy' i.val

#print axioms term_odd
#print axioms literal_iff
#print axioms positive_support_extreme
end
end TIR3.Support
