import M06V75Fibre
import M06V77Balance

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V75
open M06.V77

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

def onCycle {n : ℕ} [NeZero n] : CycleTag n → Fin n → Prop
  | .empty, _ => False
  | .whole, _ => True
  | .pair j, i => i = j ∨ i = j+1
  | .triple j, i => i = j ∨ i = j+1 ∨ i = j+2

instance {n : ℕ} [NeZero n] (t : CycleTag n) (i : Fin n) : Decidable (onCycle t i) := by
  cases t <;> unfold onCycle <;> infer_instance

instance {n : ℕ} : Fintype (CycleTag n) :=
  Fintype.ofEquiv (Bool ⊕ Fin n ⊕ Fin n) {
    toFun := fun s => match s with
      | .inl false => .empty
      | .inl true => .whole
      | .inr (.inl i) => .pair i
      | .inr (.inr i) => .triple i
    invFun := fun t => match t with
      | .empty => .inl false
      | .whole => .inl true
      | .pair i => .inr (.inl i)
      | .triple i => .inr (.inr i)
    left_inv := by rintro (a|a); · cases a <;> rfl
                   · cases a <;> rfl
    right_inv := by intro t; cases t <;> rfl }

def startTable (n : ℕ) [NeZero n] : Prop :=
  ∀ (i : Fin n) (t : CycleTag n),
    (onCycle t i ∧ ¬ onCycle t (i-1)) ↔ t = .pair i ∨ t = .triple i

def finishTable (n : ℕ) : Prop :=
  ∀ (i : Fin n) (t : CycleTag (n+1)),
    (onCycle t (i.succ+1) ∧ ¬ onCycle t (i.succ+2)) ↔
      t = .pair i.succ ∨ t = .triple i.castSucc

theorem start4 : startTable 4 := by unfold startTable; decide
theorem start5 : startTable 5 := by unfold startTable; decide
theorem finish4 : finishTable 3 := by unfold finishTable; decide
theorem finish5 : finishTable 4 := by unfold finishTable; decide

omit [Fintype V] in
theorem exit_union_masses {n : ℕ} (support : Finset (Finset V)) (u : Finset V → ℝ)
    (hu : ∀ S∈support, 0 ≤ u S) (tag : Finset V → CycleTag n)
    (i j : Fin n) (v w : V) (e : E) (ends : G.ends e = {v,w})
    (row : ∀ S∈support, 0<u S → (v∈S ∧ w∉S ↔ tag S = .pair i ∨ tag S = .triple j)) :
    outgoing G support u v e = massAt support u tag (.pair i) + massAt support u tag (.triple j) := by
  classical
  unfold outgoing massAt
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hs
  by_cases hp : 0 < u S
  · have hh : (v∈S ∧ e∉inside G S) ↔ (v∈S ∧ w∉S) := by
      rw [mem_inside_iff_endpoints G, ends, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      tauto
    simp only [hh, row S hs hp]
    rcases eq_or_ne (tag S) (.pair i) with h₁ | h₁
    · simp [h₁]
    · rcases eq_or_ne (tag S) (.triple j) with h₂ | h₂ <;> simp [h₂,h₁]
  · have hz := le_antisymm (le_of_not_gt hp) (hu S hs)
    simp [hz]

omit [Fintype V] in
theorem local_rows {n : ℕ} (support : Finset (Finset V)) (u : Finset V → ℝ)
    (hu : ∀ S∈support, 0 ≤ u S) (tag : Finset V → CycleTag (n+1))
    (v : Fin (n+1) → V) (edge : Fin (n+1) → E)
    (ends : ∀ i, G.ends (edge i) = {v i,v (i+1)})
    (prev : ∀ i : Fin (n+1), i-1+1 = i)
    (finish : finishTable n) (start : startTable (n+1))
    (row : ∀ S∈support, 0<u S → ∀ i, v i∈S ↔ onCycle (tag S) i)
    (unit : ∀ v e, e∈ports G v → outgoing G support u v e=1) :
    (∀ i, massAt support u tag (.pair i) + massAt support u tag (.triple i) = 1) ∧
    (∀ i : Fin n, massAt support u tag (.pair i.succ) + massAt support u tag (.triple i.castSucc) = 1) := by
  constructor
  · intro i
    have hend : G.ends (edge (i-1)) = {v i,v (i-1)} := by
      rw [ends, prev, Finset.pair_comm]
    have hunit := unit (v i) (edge (i-1)) ((mem_ports G _ _).mpr (by simp [hend]))
    rw [exit_union_masses G support u hu tag i i _ _ _ hend] at hunit
    · exact hunit
    · intro S hs hpos; rw [row S hs hpos, row S hs hpos]; exact start i (tag S)
  · intro i
    have hmod : i.succ + 1 + 1 = i.succ + (2 : Fin (n+1)) := by
      rw [add_assoc]
      norm_num
    have hend : G.ends (edge (i.succ+1)) = {v (i.succ+1),v (i.succ+2)} := by rw [ends,hmod]
    have hunit := unit (v (i.succ+1)) (edge (i.succ+1)) ((mem_ports G _ _).mpr (by simp [hend]))
    rw [exit_union_masses G support u hu tag i.succ i.castSucc _ _ _ hend] at hunit
    · exact hunit
    · intro S hs hpos; rw [row S hs hpos, row S hs hpos]; exact finish i (tag S)

theorem prev4 : ∀ i : Fin 4, i-1+1=i := by decide
theorem prev5 : ∀ i : Fin 5, i-1+1=i := by decide

theorem pair_triple_uniform {n : ℕ} (x y : Fin (n+1) → ℝ)
    (start : ∀ i, x i + y i = 1)
    (finish : ∀ i : Fin n, x i.succ + y i.castSucc = 1) :
    ∀ i, x i = 1-y 0 ∧ y i = y 0 := by
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨by linarith [start 0],rfl⟩
  | succ i ih =>
    have h := start i.succ
    have hh := finish i
    exact ⟨by linarith [ih.2],by linarith [ih.2]⟩

omit [Fintype V] in
theorem saturated_cycle_complete_pairs {n : ℕ} [NeZero n] (support : Finset (Finset V)) (u : Finset V → ℝ)
    (hu : ∀ S∈support, 0 ≤ u S) (tag : Finset V → CycleTag n)
    (v : V) (atIndex p q r : Fin n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : onCycle (.triple p) atIndex) (hq : onCycle (.triple q) atIndex)
    (hr : onCycle (.triple r) atIndex)
    (row : ∀ S∈support, 0<u S → (v∈S ↔ onCycle (tag S) atIndex))
    (cover3 : cover support u v = 3)
    (whole : 0 < massAt support u tag .whole)
    (θ : ℝ) (start : ∀ i, massAt support u tag (.pair i) = 1-θ)
    (finish : ∀ i, massAt support u tag (.triple i) = θ) :
    ∀ i, ∃ S∈support, 0<u S ∧ tag S = .pair i := by
  classical
  have hold : massAt support u tag .whole + massAt support u tag (.triple p) +
      massAt support u tag (.triple q) + massAt support u tag (.triple r) ≤ cover support u v := by
    unfold massAt cover
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hs
    by_cases hpos : 0 < u S
    · by_cases hw : tag S = .whole
      · have hv := (row S hs hpos).2 (by simp [hw,onCycle])
        simp [hw,hv]
      · by_cases hp' : tag S = .triple p
        · have hv := (row S hs hpos).2 (by rwa [hp'])
          simp [hp',hpq,hpr,hv]
        · by_cases hq' : tag S = .triple q
          · have hv := (row S hs hpos).2 (by rwa [hq'])
            simp [hq',Ne.symm hpq,hqr,hv]
          · by_cases hr' : tag S = .triple r
            · have hv := (row S hs hpos).2 (by rwa [hr'])
              simp [hr',Ne.symm hpr,Ne.symm hqr,hv]
            · by_cases hv : v∈S <;> simp [hw,hp',hq',hr',hv,hu S hs]
    · have h0 := le_antisymm (le_of_not_gt hpos) (hu S hs)
      simp [h0]
  simp only [finish,cover3] at hold
  intro i
  apply positive_mass_has_support
  rw [start]
  linarith

omit [Fintype V] in
theorem complete_pairs_of_cycle_data {n : ℕ} (support : Finset (Finset V)) (u : Finset V → ℝ)
    (hu : ∀ S∈support, 0 ≤ u S) (tag : Finset V → CycleTag (n+1))
    (v : Fin (n+1) → V) (edge : Fin (n+1) → E)
    (ends : ∀ i, G.ends (edge i) = {v i,v (i+1)})
    (size : n=3 ∨ n=4)
    (row : ∀ S∈support, 0<u S → ∀ i, v i∈S ↔ onCycle (tag S) i)
    (unit : ∀ v e, e∈ports G v → outgoing G support u v e=1)
    (cover3 : cover support u (v 0) = 3)
    (anchor : Finset V) (hanchor : anchor ∈ support)
    (hpos : 0 < u anchor) (hwhole : tag anchor = .whole) :
    ∀ i, ∃ S∈support, 0<u S ∧ tag S = .pair i := by
  classical
  have whole : 0 < massAt support u tag .whole := by
    have hh : anchor ∈ support.filter (fun S => tag S = .whole) :=
      Finset.mem_filter.mpr ⟨hanchor,hwhole⟩
    exact hpos.trans_le (Finset.single_le_sum (f := u) (fun S h => hu S (Finset.mem_filter.mp h).1) hh)
  have prev : ∀ i : Fin (n+1), i-1+1=i := by rcases size with rfl|rfl; exact prev4; exact prev5
  have start : startTable (n+1) := by rcases size with rfl|rfl; exact start4; exact start5
  have finish : finishTable n := by rcases size with rfl|rfl; exact finish4; exact finish5
  obtain ⟨hs,hf⟩ := local_rows G support u hu tag v edge ends prev finish start row unit
  let θ := massAt support u tag (.triple 0)
  have hu' := pair_triple_uniform (fun i => massAt support u tag (.pair i))
    (fun i => massAt support u tag (.triple i)) hs hf
  have hm := saturated_cycle_complete_pairs support u hu tag (v 0) 0
  rcases size with rfl|rfl
  · exact hm 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun S hs hp => row S hs hp 0) cover3 whole _ (fun i => (hu' i).1) (fun i => (hu' i).2)
  · exact hm 0 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun S hs hp => row S hs hp 0) cover3 whole _ (fun i => (hu' i).1) (fun i => (hu' i).2)

def shortMembershipTable (n : ℕ) [NeZero n] : Prop :=
  ∀ mask : Fin n → Bool,
    (∀ i, mask i = true) ∨
      (((Finset.univ : Finset (Fin n)).filter (fun i => mask i = true)).card ≤ 3 ∧
        ∀ i, mask i = true → mask (i-1) = true ∨ mask (i+1) = true) →
    ∃ t : CycleTag n, ∀ i, mask i = true ↔ onCycle t i

theorem shortMembership4 : shortMembershipTable 4 := by unfold shortMembershipTable; decide
theorem shortMembership5 : shortMembershipTable 5 := by unfold shortMembershipTable; decide

omit [Fintype V] in
theorem exists_labelled_catalogue {n : ℕ} (support : Finset (Finset V)) (u : Finset V → ℝ)
    (v : Fin (n+1) → V) (size : n=3 ∨ n=4) (anchor : Finset V)
    (hanchor : ∀ i, v i ∈ anchor)
    (classify : ∀ S∈support, 0<u S →
      (∀ i, v i ∈ S) ∨
      (((Finset.univ : Finset (Fin (n+1))).filter (fun i => v i ∈ S)).card ≤ 3 ∧
        ∀ i, v i ∈ S → v (i-1) ∈ S ∨ v (i+1) ∈ S)) :
    ∃ tag : Finset V → CycleTag (n+1),
      tag anchor = .whole ∧
      ∀ S∈support, 0<u S → ∀ i, v i∈S ↔ onCycle (tag S) i := by
  classical
  have ht : shortMembershipTable (n+1) := by
    rcases size with rfl|rfl; exact shortMembership4; exact shortMembership5
  have hx (S : Finset V) : ∃ t : CycleTag (n+1),
    (S=anchor → t=.whole) ∧ (S∈support → 0<u S → ∀ i, v i∈S ↔ onCycle t i) := by
    by_cases h : S=anchor
    · subst S
      exact ⟨.whole,fun _ => rfl,fun _ _ i => iff_of_true (hanchor i) trivial⟩
    · by_cases hh : S∈support ∧ 0<u S
      · obtain ⟨t,he⟩ := ht (fun i => decide (v i∈S)) (by simpa using classify S hh.1 hh.2)
        exact ⟨t,fun hc => False.elim (h hc),fun _ _ i => by simpa using he i⟩
      · exact ⟨.empty,fun hc => False.elim (h hc),fun hs hp => False.elim (hh ⟨hs,hp⟩)⟩
  choose t h using hx
  exact ⟨t,(h anchor).1 rfl,fun S => (h S).2⟩

#print axioms shortMembership4
#print axioms shortMembership5
#print axioms exists_labelled_catalogue
#print axioms complete_pairs_of_cycle_data
#print axioms prev4
#print axioms prev5
#print axioms pair_triple_uniform
#print axioms saturated_cycle_complete_pairs
#print axioms start4
#print axioms start5
#print axioms finish4
#print axioms finish5
#print axioms exit_union_masses
#print axioms local_rows
end M06.V75
