import M08V87Local

namespace TIR2.V87

/-- All slices are retained, including the empty local slice. A and U
    distinguish closed columns from (unit total) passages. -/
structure Raw where
  A : Fin 16 → ℝ
  U : Fin 16 → ℝ
  A_nonnegative : ∀ m, 0 ≤ A m
  U_nonnegative : ∀ m, 0 ≤ U m
  A_support : ∀ m, m ∉ allowedMasks → A m = 0
  U_support : ∀ m, m ∉ zeroMasks → U m = 0
  unitU : ∑ m, U m = 1
  occ_degree : ∀ i : Fin 4,
    ∑ m ∈ Finset.univ.filter (fun m => bit m i.val = 1), (A m + U m) = 1
  minority_degree :
    ∑ m ∈ Finset.univ.filter (fun m => flag m 0 = 1), (A m + U m) = 1
  selector : ∀ i : Fin 3,
    1 ≤ ∑ m ∈ Finset.univ.filter (fun m => flag m i = 1), (A m + U m)

namespace Raw

def total (r : Raw) (m : Fin 16) := r.A m + r.U m
def closedFlag (r : Raw) (i : Fin 3) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m => flag m i = 1), r.A m
def fullFlag (r : Raw) (i : Fin 3) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m => flag m i = 1), r.total m
noncomputable def excess (r : Raw) (i : Fin 3) := (r.fullFlag i - 1) / 2

theorem excess_nonneg (r : Raw) (i : Fin 3) : 0 ≤ r.excess i := by
  unfold excess fullFlag total
  linarith [r.selector i]

theorem minor_excess (r : Raw) : r.excess 0 = 0 := by
  unfold excess fullFlag total
  rw [r.minority_degree]
  ring

theorem totalSupport (r : Raw) (m : Fin 16) (hm : m ∉ allowedMasks) : r.total m = 0 := by
  have hh : zeroMasks ⊆ allowedMasks := by decide
  simp [total, r.A_support m hm, r.U_support m (fun h => hm (hh h))]

theorem restrict (w : Fin 16 → ℝ) (P : Fin 16 → Prop) [DecidablePred P]
    (hw : ∀ m, m ∉ allowedMasks → w m = 0) :
    (∑ m ∈ Finset.univ.filter P, w m) = ∑ m ∈ allowedMasks.filter P, w m := by
  symm
  apply Finset.sum_subset
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact hm.2
  · intro m hm hn
    exact hw m (fun h => hn (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hm).2⟩))

private theorem eq_filt_c0 :
    allowedMasks.filter (fun m => bit m 0 = 1) = {7,1,9} := by decide
private theorem eq_filt_c1 :
    allowedMasks.filter (fun m => bit m 1 = 1) = {7,2,10,6,14} := by decide
private theorem eq_filt_c2 :
    allowedMasks.filter (fun m => bit m 2 = 1) = {7,4,12,6,14} := by decide
private theorem eq_filt_star :
    allowedMasks.filter (fun m => bit m 3 = 1) = {8,9,10,12,14} := by decide
private theorem eq_filt_f0 :
    allowedMasks.filter (fun m => flag m 0 = 1) = {2,4,8,9,14} := by decide
private theorem eq_filt_f1 :
    allowedMasks.filter (fun m => flag m 1 = 1) = {1,4,6,8,10} := by decide
private theorem eq_filt_f2 :
    allowedMasks.filter (fun m => flag m 2 = 1) = {1,2,6,8,12} := by decide

private theorem d0 (r : Raw) : r.total 7 + r.total 1 + r.total 9 = 1 := by
  have h := r.occ_degree 0
  change (∑ m ∈ Finset.univ.filter (fun m => bit m 0 = 1), r.total m) = 1 at h
  rw [restrict _ _ r.totalSupport, eq_filt_c0] at h
  simp (disch := decide) [Finset.sum_insert] at h
  linarith

private theorem d1 (r : Raw) : r.total 7 + r.total 2 + r.total 10 + r.total 6 + r.total 14 = 1 := by
  have h := r.occ_degree 1
  change (∑ m ∈ Finset.univ.filter (fun m => bit m 1 = 1), r.total m) = 1 at h
  rw [restrict _ _ r.totalSupport, eq_filt_c1] at h
  simp (disch := decide) [Finset.sum_insert] at h
  linarith

private theorem d2 (r : Raw) : r.total 7 + r.total 4 + r.total 12 + r.total 6 + r.total 14 = 1 := by
  have h := r.occ_degree 2
  change (∑ m ∈ Finset.univ.filter (fun m => bit m 2 = 1), r.total m) = 1 at h
  rw [restrict _ _ r.totalSupport, eq_filt_c2] at h
  simp (disch := decide) [Finset.sum_insert] at h
  linarith

private theorem ds (r : Raw) : r.total 8 + r.total 9 + r.total 10 + r.total 12 + r.total 14 = 1 := by
  have h := r.occ_degree 3
  change (∑ m ∈ Finset.univ.filter (fun m => bit m 3 = 1), r.total m) = 1 at h
  rw [restrict _ _ r.totalSupport, eq_filt_star] at h
  simp (disch := decide) [Finset.sum_insert] at h
  linarith

private theorem f0 (r : Raw) : r.fullFlag 0 = r.total 2 + r.total 4 + r.total 8 + r.total 9 + r.total 14 := by
  unfold fullFlag
  rw [restrict _ _ r.totalSupport, eq_filt_f0]
  simp (disch := decide) [Finset.sum_insert]
  ring

private theorem f1 (r : Raw) : r.fullFlag 1 = r.total 1 + r.total 4 + r.total 6 + r.total 8 + r.total 10 := by
  unfold fullFlag
  rw [restrict _ _ r.totalSupport, eq_filt_f1]
  simp (disch := decide) [Finset.sum_insert]
  ring

private theorem f2 (r : Raw) : r.fullFlag 2 = r.total 1 + r.total 2 + r.total 6 + r.total 8 + r.total 12 := by
  unfold fullFlag
  rw [restrict _ _ r.totalSupport, eq_filt_f2]
  simp (disch := decide) [Finset.sum_insert]
  ring

def slice (r : Raw) : Slice where
  l := r.total 7
  x₀ := r.total 1
  x₁ := r.total 2
  x₂ := r.total 4
  d₀ := r.total 9
  d₁ := r.total 10
  d₂ := r.total 12
  b := r.total 6
  f := r.total 14
  z := r.total 8
  nonneg_l := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  nonneg_x₀ := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  nonneg_x₁ := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  nonneg_x₂ := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  nonneg_d₀ := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  nonneg_d₁ := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  nonneg_d₂ := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  nonneg_b := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  nonneg_f := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  nonneg_z := add_nonneg (r.A_nonnegative _) (r.U_nonnegative _)
  c₀ := r.d0
  c₁ := r.d1
  c₂ := r.d2
  star := r.ds
  minor := by
    have hh := r.minority_degree
    change r.fullFlag 0 = 1 at hh
    rw [r.f0] at hh
    linarith [r.d1, r.d2, r.ds]

theorem h1_eq (r : Raw) : r.slice.h₁ = r.excess 1 := by
  simp [slice, Slice.h₁, excess, r.f1]
  linarith [r.d0, r.d2, r.ds]

theorem h2_eq (r : Raw) : r.slice.h₂ = r.excess 2 := by
  simp [slice, Slice.h₂, excess, r.f2]
  linarith [r.d0, r.d1, r.ds]

theorem weighted_bounds (r : Raw) (i : Fin 3) : r.excess i ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := r.slice.bounds (by rw [r.h1_eq]; exact r.excess_nonneg 1) (by rw [r.h2_eq]; exact r.excess_nonneg 2)
  rw [r.h1_eq, r.h2_eq] at hh
  fin_cases i
  · change r.excess 0 ∈ _
    rw [r.minor_excess]
    exact ⟨le_rfl, zero_le_one⟩
  · exact hh.1
  · exact hh.2

def Canonical (r : Raw) : Prop :=
  r.A 7 = 1 ∧ r.U 8 = 1 ∧ ∀ i, r.closedFlag i = 0 ∧ r.excess i = 0

private theorem A_le (r : Raw) (i : Fin 3) (m : Fin 16) (hf : flag m i = 1) :
    r.A m ≤ r.closedFlag i :=
  Finset.single_le_sum (f := r.A) (fun k _ => r.A_nonnegative k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)

private theorem eq_one_from_A_terms (r : Raw) (i : Fin 3)
    (hA : r.closedFlag i = 0)
    (hmin : i = 0 → r.excess 1 = 0 ∧ r.excess 2 = 0) : r.slice.l = 1 := by
  have yes (m : Fin 16) (h : flag m i = 1) : r.total m = r.U m := by
    have hh := r.A_le i m h
    rw [hA] at hh
    simp [total, le_antisymm hh (r.A_nonnegative m)]
  fin_cases i
  · have hh := hmin rfl
    apply r.slice.propagation_minor (by rw [h1_eq]; exact hh.1) (by rw [h2_eq]; exact hh.2)
    change r.total 9 + r.total 14 = 0
    rw [yes 9 (by decide), yes 14 (by decide)]
    rw [r.U_support 9 (by decide), r.U_support 14 (by decide)]
    ring
  · apply r.slice.propagation_major₁ (by rw [h1_eq]; exact r.excess_nonneg 1)
    change r.total 10 + r.total 6 + r.total 1 = 0
    rw [yes 10 (by decide), yes 6 (by decide), yes 1 (by decide)]
    rw [r.U_support 10 (by decide), r.U_support 6 (by decide), r.U_support 1 (by decide)]
    ring
  · apply r.slice.propagation_major₂ (by rw [h2_eq]; exact r.excess_nonneg 2)
    change r.total 12 + r.total 6 + r.total 1 = 0
    rw [yes 12 (by decide), yes 6 (by decide), yes 1 (by decide)]
    rw [r.U_support 12 (by decide), r.U_support 6 (by decide), r.U_support 1 (by decide)]
    ring

theorem canonical_of_zero_closedFlag (r : Raw) (i : Fin 3)
    (hA : r.closedFlag i = 0)
    (hmin : i = 0 → r.excess 1 = 0 ∧ r.excess 2 = 0) : r.Canonical := by
  have hl := r.eq_one_from_A_terms i hA hmin
  obtain ⟨hx0,hx1,hx2,hd0,hd1,hd2,hb,hf,hz⟩ := r.slice.masses_forced hl
  change r.total 8 = 1 at hz
  have h8 : ∀ i : Fin 3, flag 8 i = 1 := by decide
  have hza := r.A_le i 8 (h8 i)
  rw [hA] at hza
  have hza' : r.A 8 = 0 := le_antisymm hza (r.A_nonnegative _)
  have hc : ∀ m : Fin 16, flag m 0 = 1 ∨ flag m 1 = 1 ∨ flag m 2 = 1 →
      m ≠ 8 → r.total m = 0 := by
    intro m hm hn
    by_cases hmem : m ∈ allowedMasks
    · have hcases : ∀ k : Fin 16, k ∈ allowedMasks →
          flag k 0 = 1 ∨ flag k 1 = 1 ∨ flag k 2 = 1 →
          k ≠ 8 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 14 := by decide
      rcases hcases m hmem hm hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact hx0
      · exact hx1
      · exact hx2
      · exact hb
      · exact hd0
      · exact hd1
      · exact hd2
      · exact hf
    · exact r.totalSupport m hmem
  have hunflag : ∀ (m : Fin 16) (i : Fin 3), flag m i = 1 →
      flag m 0 = 1 ∨ flag m 1 = 1 ∨ flag m 2 = 1 := by decide
  have allv (j : Fin 3) (m : Fin 16) (hm : m ∈ Finset.univ.filter (fun m => flag m j = 1)) : r.A m = 0 := by
    by_cases hh : m = 8
    · simpa [hh] using hza'
    have hnn := hc m (hunflag m j (Finset.mem_filter.mp hm).2) hh
    dsimp [total] at hnn
    linarith [r.A_nonnegative m, r.U_nonnegative m]
  have zU : r.U 8 = 1 := by simpa [total, hza'] using hz
  have ll : r.A 7 = 1 := by
    change r.total 7 = 1 at hl
    simpa [total, r.U_support 7 (by decide)] using hl
  refine ⟨ll, zU, fun j => ⟨Finset.sum_eq_zero (allv j), ?_⟩⟩
  have v1 := r.h1_eq
  have v2 := r.h2_eq
  fin_cases j
  · exact r.minor_excess
  · change r.excess 1 = 0
    rw [←v1]
    simp only [Slice.h₁, hl, hd0, hd2, hf]
    ring
  · change r.excess 2 = 0
    rw [←v2]
    simp only [Slice.h₂, hl, hd0, hd1, hf]
    ring

end Raw
end TIR2.V87
