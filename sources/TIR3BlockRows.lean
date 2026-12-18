import TIR3FixedSupportLP
import TIR3VertexDenominators

open scoped BigOperators
namespace TIR3.Support
set_option maxHeartbeats 1800000
noncomputable section
variable {O I D K : Type*} [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq D]
variable (col : I → O → F) (ob : O → D) (block : I → D)
variable (term : K → O → F) (tb : K → D) (d : D)

abbrev Idx := {i : I // block i = d}

def LocalMask (H : O → F) : Prop :=
  (∀ p, ob p ≠ d → H p = 0) ∧ maskParity H = 1

abbrev LocalRow :=
  Idx block d ⊕ ({p : O // ob p = d} ⊕ ({H : O → F // LocalMask ob d H} ⊕ {t : K // tb t = d}))

local instance : DecidablePred (LocalMask ob d) := Classical.decPred _

def bit (f : F) : ℤ := if f = 1 then 1 else 0

def entry : LocalRow ob block tb d → Idx block d → ℤ
  | .inl j, i => if i = j then 1 else 0
  | .inr (.inl p), i => bit (col i p)
  | .inr (.inr (.inl H)), i => bit (trace col H i)
  | .inr (.inr (.inr t)), i => bit (trace col (term t) i)

def rhs : LocalRow ob block tb d → ℤ
  | .inl _ => 0
  | .inr _ => 1

def isEq : LocalRow ob block tb d → Prop
  | .inr (.inl _) | .inr (.inr (.inr _)) => True
  | _ => False

theorem entry_binary (j : LocalRow ob block tb d) (i : Idx block d) :
    entry col ob block term tb d j i = 0 ∨ entry col ob block term tb d j i = 1 := by
  classical
  rcases j with j | (p | (H | t)) <;> simp only [entry,bit] <;> split <;> simp

theorem cost_extend (w : Idx block d → ℝ) (f : I → F) :
    cost (extend block d w) (project block d f) =
      ∑ i : Idx block d, if f i = 1 then w i else 0 := by
  classical
  let g (i : I) := if f i = 1 then extend block d w i else 0
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => block i = d), g i := by
      unfold cost
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : block i = d <;> simp [project,extend,h,g]
    _ = ∑ i : Idx block d, g i :=
      Finset.sum_subtype (p := fun i => block i = d) _ (fun _ => by simp) g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [g,extend,i.2]

theorem block_rows {n : ℕ} (e : Fin n ≃ Idx block d) (z : Fin n → ℝ) :
    z ∈ TIR3.Denominator.feasible
        (TIR3.Denominator.row (fun j i => entry col ob block term tb d j (e i)))
        (fun j => (rhs ob block tb d j : ℝ)) (isEq ob block tb d) ↔
    BlockFeasible col ob block term tb d (extend block d (z ∘ e.symm)) := by
  classical
  have er (j : LocalRow ob block tb d) :
      TIR3.Denominator.row (fun j i => entry col ob block term tb d j (e i)) j z =
      ∑ i : Idx block d, (entry col ob block term tb d j i : ℝ) * (z (e.symm i)) := by
    change (∑ i : Fin n, (entry col ob block term tb d j (e i) : ℝ) * z i) = _
    rw [← e.sum_comp]
    simp
  have nonneg (j : Idx block d) :
    (∑ i : Idx block d, (entry col ob block term tb d (.inl j) i : ℝ) * z (e.symm i)) =
      z (e.symm j) := by simp [entry, apply_ite, Finset.sum_ite_eq']
  have cb (f : I → F) :
      (∑ i : Idx block d, (bit (f i) : ℝ) * z (e.symm i)) =
      cost (extend block d (z ∘ e.symm)) (project block d f) := by
    rw [cost_extend]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : f i = 1 <;> simp [bit,h]
  let w := extend block d (z ∘ e.symm)
  let A : Matrix (LocalRow ob block tb d) (Fin n) ℤ := fun j i => entry col ob block term tb d j (e i)
  have h1 (j : Idx block d) :
      TIR3.Denominator.row A (.inl j) z = z (e.symm j) := (er _).trans (nonneg j)
  have h2 (p : {p : O // ob p = d}) :
      TIR3.Denominator.row A (.inr (.inl p)) z = cost w (project block d (fun i => col i p)) :=
    (er _).trans (cb (fun i => col i p))
  have h3 (H : {H : O → F // LocalMask ob d H}) :
      TIR3.Denominator.row A (.inr (.inr (.inl H))) z = cost w (project block d (trace col H)) :=
    (er _).trans (cb (trace col H))
  have h4 (t : {t : K // tb t = d}) :
      TIR3.Denominator.row A (.inr (.inr (.inr t))) z =
        cost w (project block d (trace col (term t))) :=
    (er _).trans (cb (trace col (term t)))
  change z ∈ TIR3.Denominator.feasible (TIR3.Denominator.row A)
    (fun j => (rhs ob block tb d j : ℝ)) (isEq ob block tb d) ↔ BlockFeasible col ob block term tb d w
  constructor
  · intro hz
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      have h := (hz (.inl ⟨i,hi⟩)).1
      simp only [rhs, Int.cast_zero, h1] at h
      simpa [w,extend,hi] using h
    · intro p hp
      exact (h2 ⟨p,hp⟩).symm.trans (by simpa only [rhs, Int.cast_one] using (hz (.inr (.inl ⟨p,hp⟩))).2 trivial)
    · intro H hH hodd
      simpa only [rhs, Int.cast_one, h3] using (hz (.inr (.inr (.inl ⟨H,hH,hodd⟩)))).1
    · intro t ht
      exact (h4 ⟨t,ht⟩).symm.trans (by simpa only [rhs, Int.cast_one] using (hz (.inr (.inr (.inr ⟨t,ht⟩)))).2 trivial)
  · intro h j
    change _ ≤ TIR3.Denominator.row A j z ∧ (isEq ob block tb d j → TIR3.Denominator.row A j z = _)
    rcases j with i | (p | (H | t))
    · rw [h1]
      simpa [rhs,isEq,w,extend,i.2] using h.1 i i.2
    · rw [h2]
      simp [rhs,isEq,h.2.1 p p.2]
    · rw [h3]
      simpa [rhs,isEq] using h.2.2.1 H H.2.1 H.2.2
    · rw [h4]
      simp [rhs,isEq,h.2.2.2 t t.2]

#print axioms block_rows
end
end TIR3.Support
