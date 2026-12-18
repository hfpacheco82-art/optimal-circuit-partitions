import M08V87PartitionPrice
import M08V87Literal

open scoped BigOperators
namespace TIR2.V87.RawPartition
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable {B : OpenIncidences V}
variable (P : RawPartition B C)

def push (w : C → ℝ) (M : V → Fin 16) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => P.mask c = M), w c

theorem push_sum (w : C → ℝ) (Q : (V → Fin 16) → Prop) [DecidablePred Q] :
    (∑ M ∈ Finset.univ.filter Q, P.push w M) =
      ∑ c ∈ Finset.univ.filter (fun c => Q (P.mask c)), w c := by
  unfold push
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
    Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.filter Q) P.mask w

theorem push_full (w : C → ℝ) :
    (∑ M, P.push w M) = ∑ c, w c := by
  unfold push
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) w

theorem push_nonneg {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (M : V → Fin 16) :
    0 ≤ P.push w M := Finset.sum_nonneg fun c _ => hw c

theorem push_support (w : C → ℝ) (M : V → Fin 16) (hp : 0 < P.push w M) :
    ∃ c, P.mask c = M ∧ w c ≠ 0 := by
  by_contra! h
  have haz : P.push w M = 0 := Finset.sum_eq_zero fun c hc => h c (Finset.mem_filter.mp hc).2
  rw [haz] at hp
  exact (lt_irrefl _) hp

def wA (c : C) : ℝ := if c = P.through then 0 else 1
def wU (c : C) : ℝ := if c = P.through then 1 else 0

private theorem wAU (c : C) : P.wA c + P.wU c = 1 := by
  unfold wA wU
  split_ifs <;> norm_num

theorem push_add (M : V → Fin 16) :
    P.push P.wA M + P.push P.wU M = P.push (fun _ => 1) M := by
  unfold push
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => P.wAU c

private theorem bit_filter_card (v : V) (i : Fin 4) :
    (Finset.univ.filter (fun c => bit (P.mask c v) i.val = 1)).card = 1 := by
  have H := P.cover v i
  have bitBool : ∀ (m : Fin 16) (i : Fin 4), bit m i.val = if bit m i.val = 1 then 1 else 0 := by decide
  calc
    _ = ∑ _c ∈ Finset.univ.filter (fun c => bit (P.mask c v) i.val = 1), 1 := by simp
    _ = ∑ c, bit (P.mask c v) i.val := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun c _ => (bitBool _ _).symm)
    _ = 1 := H

theorem flag_filter_card (v : V) (i : Fin 3) :
    (Finset.univ.filter (fun c => flag (P.mask c v) i = 1)).card =
      ∑ c, flag (P.mask c v) i := by
  have flagBool : ∀ (m : Fin 16) (i : Fin 3), flag m i = if flag m i = 1 then 1 else 0 := by decide
  calc
    _ = ∑ _c ∈ Finset.univ.filter (fun c => flag (P.mask c v) i = 1), 1 := by simp
    _ = _ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun c _ => (flagBool _ _).symm)

def toSelector (o : BipolarData B)
    (ht : flag (P.mask P.through B.left) 0 = 1 ∧ flag (P.mask P.through B.right) 0 = 1) :
    SelectorMasks B where
  A := P.push P.wA
  U := P.push P.wU
  A_nonnegative := P.push_nonneg (by intro c; unfold wA; split_ifs <;> norm_num)
  U_nonnegative := P.push_nonneg (by intro c; unfold wU; split_ifs <;> norm_num)
  closed_tight := by
    intro M h
    obtain ⟨c,he,hc⟩ := P.push_support _ _ h
    have hc' : c ≠ P.through := fun h => hc (by simp [wA,h])
    exact he ▸ ⟨P.matchEdge c,P.matchPort c hc',(P.tight_and_minor o).1 c hc'⟩
  passage_tight := by
    intro M h
    obtain ⟨c,he,hc⟩ := P.push_support _ _ h
    have hc' : c = P.through := by
      by_contra hn
      exact hc (by simp [wU,hn])
    subst c
    exact he ▸ ⟨P.matchEdge P.through,ht,(P.tight_and_minor o).2.1⟩
  unitU := by rw [P.push_full]; simp [wU,Finset.sum_ite_eq']
  occ_degree := by
    intro v i
    simp_rw [P.push_add]
    rw [P.push_sum]
    simp [P.bit_filter_card v i]
  minority_degree := by
    intro v
    simp_rw [P.push_add]
    rw [P.push_sum]
    simp [(P.flag_filter_card v 0).trans ((P.tight_and_minor o).2.2 v)]
  selector := by
    intro v i
    simp_rw [P.push_add]
    rw [P.push_sum]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [P.flag_filter_card]
    exact_mod_cast P.rowCount v i

theorem selector_excess_half (o : BipolarData B)
    (ht : flag (P.mask P.through B.left) 0 = 1 ∧ flag (P.mask P.through B.right) 0 = 1)
    (v : V) (i : Fin 3) :
    (((P.toSelector o ht).propagation o).localMass v).excess i =
      ((∑ c, flag (P.mask c v) i : ℕ) - 1 : ℝ) / 2 := by
  simp only [SelectorMasks.propagation, Raw.excess, Raw.fullFlag, Raw.total,
    SelectorMasks.raw, ← SelectorMasks.project_add, SelectorMasks.project_filter]
  change ((∑ M ∈ Finset.univ.filter (fun M => flag (M v) i = 1),
    (P.push P.wA M + P.push P.wU M)) - 1) / 2 = _
  simp_rw [P.push_add]
  rw [P.push_sum]
  simp [P.flag_filter_card]

end
end TIR2.V87.RawPartition
