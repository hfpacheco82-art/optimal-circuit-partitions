import M08V88BuildOpening
import M08V88LiteralRows

open scoped BigOperators
namespace TIR2.V88.Separators

open TIR2.V57.Geometry TIR2.Amigo05.V70
variable {V I : Type*}
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} {L : SideLabels M}
variable (N : Numbering (adj := adj))

section Finite
variable [Fintype V] [DecidableEq V]

/-- A row of the literal F2 incidence syndrome after the two ports are opened. -/
structure PhysicalRow (A : V → V → Prop) where
  v : V
  j : Fin 3
  w : V
  k : Fin 3
  right : N.nbr v j = w
  left : N.nbr w k = v
  keep : A v w

def pointSig {A : V → V → Prop} (p : V × Fin 4) (e : PhysicalRow N A) : ZMod 2 :=
  (if p.1 = e.v ∧ p.2.val ≠ e.j.val then 1 else 0) +
  (if p.1 = e.w ∧ p.2.val ≠ e.k.val then 1 else 0)

noncomputable def points (m : V → Mask) : Finset (V × Fin 4) :=
  Finset.univ.filter fun p => hasPoint (m p.1) p.2

@[simp] theorem points_iff (m : V → Mask) (p : V × Fin 4) :
    p ∈ points m ↔ hasPoint (m p.1) p.2 = true := by simp [points]

def fromPoints (S : Finset (V × Fin 4)) : V → Mask :=
  fun v => (decide ((v,0) ∈ S),decide ((v,1) ∈ S),decide ((v,2) ∈ S),decide ((v,3) ∈ S))

@[simp] theorem points_fromPoints (S : Finset (V × Fin 4)) : points (fromPoints S) = S := by
  ext p
  rcases p with ⟨v,j⟩
  rw [points_iff]
  fin_cases j <;> simp [fromPoints,hasPoint]

theorem submask_from_subset {S : Finset (V × Fin 4)} {m : V → Mask} (h : S ⊆ points m) :
    ∀ v, subMask (fromPoints S v) (m v) := by
  intro v
  have hh (j : Fin 4) := fun p : (v,j) ∈ S => (points_iff m _).mp (h p)
  refine ⟨?_,?_,?_,?_⟩
  · simpa [fromPoints,hasPoint] using hh 0
  · simpa [fromPoints,hasPoint] using hh 1
  · simpa [fromPoints,hasPoint] using hh 2
  · simpa [fromPoints,hasPoint] using hh 3

theorem point_bit_parity (m : Mask) (j : Fin 3) :
    (∑ p : Fin 4, if hasPoint m p = true ∧ p.val ≠ j.val then (1:ZMod 2) else 0) =
      if flagAt m j = true then 1 else 0 := by
  rcases m with ⟨a,b,c,d⟩
  fin_cases j <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem physical_row_parity {A : V → V → Prop} (m : V → Mask) (e : PhysicalRow N A) :
    (∑ p ∈ points m, pointSig N p e) =
      (if flagAt (m e.v) e.j = true then (1:ZMod 2) else 0) +
      (if flagAt (m e.w) e.k = true then 1 else 0) := by
  classical
  have hh (v : V) (j : Fin 3) :
      (∑ p ∈ points m, if p.1 = v ∧ p.2.val ≠ j.val then (1:ZMod 2) else 0) =
        if flagAt (m v) j = true then 1 else 0 := by
    rw [points,Finset.sum_filter,Fintype.sum_prod_type]
    simp only [← ite_and]
    have rewrite (u : V) (p : Fin 4) :
        (if hasPoint (m u) p = true ∧ (u = v ∧ p.val ≠ j.val) then (1:ZMod 2) else 0) =
          if u = v then (if hasPoint (m u) p = true ∧ p.val ≠ j.val then 1 else 0) else 0 := by
      by_cases h : u = v <;> simp [h]
    simp_rw [rewrite]
    rw [Finset.sum_eq_single v]
    · simpa only [if_pos rfl] using point_bit_parity (m v) j
    · intro u hu hne
      simp [hne]
    · simp
  unfold pointSig
  rw [Finset.sum_add_distrib,hh,hh]

theorem xor_closed_iff_coh {A : V → V → Prop} (m : V → Mask) :
    (∀ e : PhysicalRow N A, ∑ p ∈ points m, pointSig N p e = 0) ↔ OpenCoh N A m := by
  have H (a b : Bool) : ((if a = true then (1:ZMod 2) else 0) +
      (if b = true then 1 else 0) = 0) ↔ a = b := by cases a <;> cases b <;> decide
  constructor
  · intro hm v w j k h₁ h₂ h₃
    let e : PhysicalRow N A := ⟨v,j,w,k,h₁,h₂,h₃⟩
    exact (H _ _).mp ((physical_row_parity N m e).symm.trans (hm e))
  · intro hm e
    rw [physical_row_parity,H]
    exact hm e.v e.w e.j e.k e.right e.left e.keep

/-- Literal mask minimality is converted to the finite-set syndrome used
by the full LP, on the original occurrences and exactly the retained rows. -/
theorem pointCircuit_of_open {A : V → V → Prop} {m : V → Mask}
    (hm : MinimalOpen N A m) : _root_.M08.V85.Circuit (pointSig N (A := A)) (points m) := by
  refine ⟨?_,(xor_closed_iff_coh N m).mpr hm.1,?_⟩
  · obtain ⟨v,hv⟩ := hm.2.1
    obtain ⟨j,hj⟩ := point_of_nonzero (m v) hv
    exact ⟨(v,j),(points_iff _ _).mpr hj⟩
  · intro S hs hsne hzero
    have H := (xor_closed_iff_coh N (fromPoints S)).mp (by rwa [points_fromPoints])
    have hn : ∃ v, fromPoints S v ≠ zeroMask := by
      obtain ⟨⟨v,j⟩,hj⟩ := hsne
      refine ⟨v,fun h => ?_⟩
      have hh := (points_iff (fromPoints S) (v,j)).mp (by rwa [points_fromPoints])
      simp [h] at hh
    have he := hm.2.2 (fromPoints S) (submask_from_subset hs) H hn
    rw [← he,points_fromPoints]

variable [Fintype I] [DecidableEq I]

/-- Integral witness in the literal LP. All odd rows are included. -/
theorem partition_literal_feasible (L : SideLabels M) (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) :
    ∃ z, TIR2.M08.V88.LiteralFeasible (pointSig N (A := Enabled s t)) z ∧
      (∑ c, z c) = (Fintype.card V : ℝ) + 1 := by
  classical
  let col : AllIndex L → TIR2.M08.V88.LCols (pointSig N (A := Enabled s t)) := fun i =>
    ⟨points (allColumn N sym i),pointCircuit_of_open N
      (allColumn_minimal_after_open N sym irrefl cub bc hs hopen i)⟩
  have hex (p : V × Fin 4) : ∃! c : AllIndex L, p ∈ (col c).val := by
    simpa [col] using (allColumn_cover (L := L) N sym irrefl p.1 p.2)
  let own (p : V × Fin 4) : AllIndex L := Classical.choose (hex p)
  have he (p : V × Fin 4) (c : AllIndex L) : p ∈ (col c).val ↔ own p = c := by
    have h := Classical.choose_spec (hex p)
    constructor
    · exact fun hp => (h.2 c hp).symm
    · intro he
      rw [← he]
      exact h.1
  have hinj : Function.Injective col := by
    intro a b hab
    obtain ⟨p,hp⟩ := (col a).property.1
    have hq : p ∈ (col b).val := hab ▸ hp
    exact ((he p a).mp hp).symm.trans ((he p b).mp hq)
  obtain ⟨z,hz,hz',_⟩ := TIR2.M08.V88.witness_partition (pointSig N (A := Enabled s t)) own
    ⟨col,hinj⟩ (fun c p => he p c)
  refine ⟨z,hz,?_⟩
  rw [hz',num_columns_after_open (L := L) sym irrefl cub bc hs hopen]
  push_cast
  rfl

end Finite
#print axioms pointCircuit_of_open
#print axioms partition_literal_feasible
end TIR2.V88.Separators
