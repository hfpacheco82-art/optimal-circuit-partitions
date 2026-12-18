import CP07V97Balanced
import CP07V97Incidence
import CP07V95ModRank
import CP07V96Cooperation

open scoped BigOperators
open Submodule TIR2.CP07.V96

namespace CP07V97.AM11
noncomputable section
open Classical

variable {S K : Type*} [Fintype S] [Fintype K]

def binaryRowRank (B : S → K → Bit) : Nat :=
  Module.finrank Bit (span Bit (Set.range B))

/-- The basis is chosen in the binary row space. Lifting its coordinates
to 0/1 and balancing each dependence yields the same binary matrix and
optimal real rank, with a uniform bound on the integer entries. -/
theorem balanced_minimum_rank_lift (B : S → K → Bit) :
    ∃ D : S → K → ℤ,
      (∀ s k, |D s k| ≤ ((binaryRowRank B+1)/2 : Nat) ∧ (D s k : Bit) = B s k) ∧
      rowRank (fun s k => (D s k : ℝ)) = binaryRowRank B := by
  let R := span Bit (Set.range B)
  let r := binaryRowRank B
  let basis : Basis (Fin r) Bit R := Module.finBasis Bit R
  let row (s : S) : R := ⟨B s, subset_span (Set.mem_range_self s)⟩
  let f (i : Fin r) (k : K) : Bool := decide ((basis i).val k = 1)
  let pick (s : S) : Finset (Fin r) := Finset.univ.filter (fun i => basis.repr (row s) i = 1)
  have pick_bound (s : S) : (pick s).card ≤ r :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  choose P hP hsize hbal using fun s => balanced_row f (pick s) r (pick_bound s)
  let D (s : S) (k : K) : ℤ :=
    (∑ i ∈ P s, if f i k then 1 else 0) -
    (∑ i ∈ pick s \ P s, if f i k then 1 else 0)
  have H (s : S) (k : K) :
      |D s k| ≤ ((r+1)/2 : Nat) ∧ (D s k : Bit) = B s k := by
    refine ⟨(hbal s k).1, (hbal s k).2.trans ?_⟩
    have Hb := congrArg (fun (u : R) => u.val k) (basis.sum_repr (row s))
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul] at Hb
    change (∑ i, basis.repr (row s) i * (basis i).val k) = B s k at Hb
    rw [← Hb]
    unfold pick
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have q : ∀ a b : Bit,
        (if a = 1 then (if (decide (b = 1) : Bool) then 1 else 0) else 0) = a * b := by decide
    exact q _ _
  refine ⟨D,H,le_antisymm ?_ ?_⟩
  · let G (i : Fin r) (k : K) : ℝ := if f i k then 1 else 0
    have sub : span ℝ (Set.range (fun s k => (D s k : ℝ))) ≤ span ℝ (Set.range G) := by
      apply span_le.mpr
      rintro _ ⟨s,rfl⟩
      have hh : (fun k => (D s k : ℝ)) =
          ((∑ i ∈ P s, G i) - (∑ i ∈ pick s \ P s, G i)) := by
        funext k
        simp only [D,Int.cast_sub,Int.cast_sum,Pi.sub_apply,Finset.sum_apply]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
          by_cases hf : f i k = true <;> simp [G,hf]
      change (fun k => (D s k : ℝ)) ∈ _
      rw [hh]
      exact Submodule.sub_mem _
        (Submodule.sum_mem _ (fun i _ => subset_span (Set.mem_range_self i)))
        (Submodule.sum_mem _ (fun i _ => subset_span (Set.mem_range_self i)))
    exact (Submodule.finrank_mono sub).trans (by
      simpa [r] using (finrank_range_le_card (R := ℝ) G))
  · have hh : (fun s k => (D s k : Bit)) = B := funext (fun s => funext (fun k => (H s k).2))
    have low := TIR2.CP07.V95.binary_rank_le_real D
    rwa [hh] at low

/-- An allowed marginal vector is exactly an integer lift of the desired
binary row that can be read off the occurrence overlap, block by block. -/
def occurrenceLift {E : K → Type*} [∀ k, Fintype (E k)] (m : Nat)
    (left right : (k : K) → E k → OpenVertices (2*m)) (B : S → K → Bit)
    (s : S) (d : Marginal K) : Prop :=
  ∃ D : K → ℤ, (∀ k, d k = (D k : ℝ)) ∧ ∀ k,
    (D k : Bit) = B s k ∧
      ∃ mask : E k → Bit, effect (incidence (left k) (right k) mask) = D k

/-- Once a physical block is known to have the precise v97 overlap,
the transfer to an optimal coefficient lift requires no additional
existence hypothesis on local masks. -/
theorem occurrenceLift_minRank_with_capacity {E : K → Type*} [∀ k, Fintype (E k)] (m : Nat)
    (left right : (k : K) → E k → OpenVertices (2*m))
    (physical : ∀ (k : K) (d : ℤ), -(2 * (m : ℤ)) ≤ d → d ≤ 2 * (m : ℤ) →
      ∃ mask : E k → Bit, effect (incidence (left k) (right k) mask) = d)
    (B : S → K → Bit)
    (cap : (binaryRowRank B + 1)/2 ≤ 2*m) :
    minRank (occurrenceLift m left right B) = binaryRowRank B ∧
    ∃ d, Lift (occurrenceLift m left right B) d := by
  obtain ⟨D,hD,hrank⟩ := balanced_minimum_rank_lift B
  have H : Lift (occurrenceLift m left right B) (fun s k => (D s k : ℝ)) := by
    intro s
    refine ⟨D s,fun _ => rfl,fun k => ⟨(hD s k).2,?_⟩⟩
    have hb := (hD s k).1
    have hc : (((binaryRowRank B + 1)/2 : Nat) : ℤ) ≤ 2*(m : ℤ) := by exact_mod_cast cap
    rw [abs_le] at hb
    exact physical k (D s k) (by omega) (by omega)
  have upper := minRank_le _ H
  rw [hrank] at upper
  refine ⟨le_antisymm upper ?_,⟨_,H⟩⟩
  obtain ⟨d,hd,hr⟩ := minRank_attained _ ⟨_,H⟩
  choose D' hReal hBit using hd
  have eqR : (fun s k => (D' s k : ℝ)) = d := funext (fun s => funext (fun k => (hReal s k).symm))
  have eqB : (fun s k => (D' s k : Bit)) = B := funext (fun s => funext (fun k => (hBit s k).1))
  have lower := TIR2.CP07.V95.binary_rank_le_real D'
  rw [eqR,eqB] at lower
  exact lower.trans_eq hr

theorem occurrenceLift_minRank {E : K → Type*} [∀ k, Fintype (E k)] (m : Nat)
    (left right : (k : K) → E k → OpenVertices (2*m))
    (conn : ∀ k u v, component (left k) (right k) u = component (left k) (right k) v)
    (B : S → K → Bit)
    (cap : (binaryRowRank B + 1)/2 ≤ 2*m) :
    minRank (occurrenceLift m left right B) = binaryRowRank B ∧
    ∃ d, Lift (occurrenceLift m left right B) d :=
  occurrenceLift_minRank_with_capacity m left right
    (fun k d h₁ h₂ => (connected_occurrence_spectrum _ _ (conn k) _).mpr ((v97_spectrum _ _).mpr ⟨h₁,h₂⟩))
    B cap

theorem sufficient_size_for_rank {E : K → Type*} [∀ k, Fintype (E k)]
    (B : S → K → Bit) (r : Nat) (hr : binaryRowRank B = r)
    (left right : (k : K) → E k → OpenVertices (2*((r+3)/4)))
    (conn : ∀ k u v, component (left k) (right k) u = component (left k) (right k) v) :
    minRank (occurrenceLift ((r+3)/4) left right B) = r ∧
      ∃ d, Lift (occurrenceLift ((r+3)/4) left right B) d := by
  simpa only [hr] using occurrenceLift_minRank _ left right conn B (by rw [hr]; exact capacity_sufficient r)

end
end CP07V97.AM11

#print axioms CP07V97.AM11.balanced_minimum_rank_lift
#print axioms CP07V97.AM11.occurrenceLift_minRank
#print axioms CP07V97.AM11.sufficient_size_for_rank
