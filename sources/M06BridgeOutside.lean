import M06BridgeSyndrome
import M05V70Residual

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70

namespace M06.Bridge

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

theorem coherent_positive_price (q : V → ℚ) (hq : ∀ v, 0 ≤ q v) (hb : geomBudget G q)
    (m : V → Mask) (hm : coherent L m) (hne : ∃ v, m v ≠ zeroMask) :
    1 ≤ ∑ v, localPrice (q v) (m v) := by
  classical
  by_cases hn : (activeVertices m).Nonempty
  · have H := direct_disconnected_bound q hq hb (activeVertices m) (activeEdges L m)
      (active_inside L m hm) hn (fun v hv => by rw [active_degree L m hm]; simpa [activeVertices] using hv)
    unfold directSupportPrice at H
    simp_rw [active_degree L m hm] at H
    exact H.trans ((Finset.sum_le_sum (s := activeVertices m) (fun v _ => local_lower (q v) (m v))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => local_nonneg _ (hq v) _)))
  · obtain ⟨v,hv⟩ := hne
    have H : t (m v) = 0 := by
      by_contra ht
      exact hn ⟨v, by simp [activeVertices]; omega⟩
    have hp := ((zero_flags_masks (m v)).mp H).resolve_left hv
    have haux : localPrice (q v) (m v) = 1 := by rw [hp]; norm_num [localPrice,cornerTrio,k,s,t,flags]
    rw [← haux]
    exact Finset.single_le_sum (fun u _ => local_nonneg _ (hq u) _) (Finset.mem_univ _)

theorem exterior_price_nonneg (q : V → ℚ) (hq : ∀ v, 0 ≤ q v) (m : V → Mask) :
    0 ≤ ∑ v, localPrice (q v) (m v) := Finset.sum_nonneg fun v _ => local_nonneg _ (hq v) _

theorem exterior_price_pos (q : V → ℚ) (hq : ∀ v, 0 < q v) (m : V → Mask)
    (hne : ∃ v, m v ≠ zeroMask) : 0 < ∑ v, localPrice (q v) (m v) := by
  obtain ⟨v,hv⟩ := hne
  exact (positive_nonempty _ (hq v) _ hv).trans_le
    (Finset.single_le_sum (fun u _ => local_nonneg _ (hq u).le _) (Finset.mem_univ _))

def externalPrice (q : V → ℚ) (m : V → Mask) : ℝ :=
  96 * ((∑ v, localPrice (q v) (m v) : ℚ):ℝ)

theorem exterior_price_96 (q : V → ℚ) (hq : ∀ v, 0 ≤ q v) (hb : geomBudget G q)
    (m : V → Mask) (hm : coherent L m) (hne : ∃ v, m v ≠ zeroMask) :
    96 ≤ externalPrice q m := by
  have H := coherent_positive_price L q hq hb m hm hne
  have Hr : (1:ℝ) ≤ ((∑ v, localPrice (q v) (m v):ℚ):ℝ) := by exact_mod_cast H
  unfold externalPrice
  linarith

theorem exterior_price_48 (q : V → ℚ) (hq : ∀ v, 0 ≤ q v) (hb : geomBudget G q)
    (m : V → Mask) (e : E) (x : V) (hx : singleDisagreement L m e x) :
    48 ≤ externalPrice q m := by
  have H := residual_half_unit L q hq hb m e x hx
  have Hr := (Rat.cast_le (K := ℝ)).mpr H
  norm_num at Hr
  unfold externalPrice
  push_cast
  linarith

theorem exterior_price_zero (q : V → ℚ) : externalPrice q (fun _ => zeroMask) = 0 := by
  have H (r : ℚ) : localPrice r zeroMask = 0 := by simp [localPrice,zeroMask,k,s,t,flags]
  simp [externalPrice,H]


def maskDiff (m n : Mask) : Mask :=
  (m.1 && !n.1, m.2.1 && !n.2.1, m.2.2.1 && !n.2.2.1, m.2.2.2 && !n.2.2.2)

private theorem local_counts_split (m n : Mask) (hn : subMask n m) :
    k m = k n + k (maskDiff m n) ∧ s m = s n + s (maskDiff m n) ∧
      t m ≤ t n + t (maskDiff m n) := by
  obtain ⟨a,b,c,d⟩ := m
  obtain ⟨e,f,g,h⟩ := n
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    (first | decide | exact False.elim (by simp [subMask] at hn))

theorem local_price_superadd (q : ℚ) (hq : q ≤ 1/6) (m n : Mask) (hn : subMask n m) :
    localPrice q n + localPrice q (maskDiff m n) ≤ localPrice q m := by
  obtain ⟨hk,hs,ht⟩ := local_counts_split m n hn
  have ht' : (t m : ℚ) ≤ (t n:ℚ) + t (maskDiff m n) := by exact_mod_cast ht
  have H := mul_le_mul_of_nonneg_left ht' (odd_mult_nonnegative q hq)
  unfold localPrice
  rw [hk,hs]
  push_cast
  linarith

theorem pointSet_diff (m n : V → Mask) :
    toPointSet (fun v => maskDiff (m v) (n v)) = toPointSet m \ toPointSet n := by
  ext ⟨v,i⟩
  rw [Finset.mem_sdiff,mem_toPointSet,mem_toPointSet,mem_toPointSet]
  fin_cases i <;> simp [maskDiff,selected]

theorem tight_coherent_minimal (q : V → ℚ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1/6)
    (hb : geomBudget G q) (m : V → Mask) (hm : coherent L m)
    (hne : ∃ v, m v ≠ zeroMask) (ht : ∑ v, localPrice (q v) (m v) = 1) :
    minimal L m := by
  classical
  refine ⟨hm,hne,?_⟩
  intro n hn hco hex
  by_contra hneq
  let d : V → Mask := fun v => maskDiff (m v) (n v)
  have heq : toPointSet d = toPointSet m \ toPointSet n := pointSet_diff m n
  have hsub := (pointSet_subset n m).2 hn
  have hdiff : (toPointSet m \ toPointSet n).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun hh => hneq (pointSetEquiv.injective (Finset.Subset.antisymm hsub hh)))
  have hdne := (pointSet_nonempty d).1 (heq.symm ▸ hdiff)
  have hdco : coherent L d := by
    apply (pointSet_zero_iff L d).1
    intro e
    rw [heq]
    have he := Finset.sum_sdiff hsub (f := fun p => signature L p e)
    rw [(pointSet_zero_iff L m).2 hm e,(pointSet_zero_iff L n).2 hco e,add_zero] at he
    exact he
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun v _ => local_price_superadd (q v) (hq v).2 (m v) (n v) (hn v))
  rw [Finset.sum_add_distrib,ht] at H
  have hp := coherent_positive_price L q (fun v => (hq v).1) hb n hco hex
  have hp' := coherent_positive_price L q (fun v => (hq v).1) hb d hdco hdne
  change (∑ v, localPrice (q v) (n v)) + ∑ v, localPrice (q v) (d v) ≤ 1 at H
  linarith



theorem exterior_average_upper {C : Type*} [Fintype C]
    (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hq : ∀ v, q v ≤ 1/6) (hunit : (∑ v,q v) = 1)
    (hk : ∀ v, (∑ c, z c * (k (m c v):ℝ))=3)
    (hs : ∀ v, (∑ c, z c * (s (m c v):ℝ))=1)
    (hp : ∀ v, 3 ≤ RealLP.parityMass m z v) :
    (∑ c, z c * externalPrice q (m c)) ≤ 96*((Fintype.card V:ℝ)+1) := by
  let r : V → ℝ := fun v => (q v:ℝ)
  have hr (v : V) : r v ≤ 1/6 := by
    have H := (Rat.cast_le (K := ℝ)).mpr (hq v)
    push_cast at H
    exact H
  have Hunit : (∑ v,r v)=1 := by dsimp [r]; exact_mod_cast hunit
  have H := RealLP.dual_identity m z r hk hs
  rw [Hunit] at H
  have HP : 0 ≤ ∑ v, RealLP.oddMult (r v) * (RealLP.parityMass m z v - 3) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (RealLP.odd_mult_nonnegative _ (hr v)) (by linarith [hp v])
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at H HP
  have HE (c : C) : externalPrice q (m c) = 96 * RealLP.columnPrice m r c := by
    dsimp [r,externalPrice]
    rw [RealLP.rational_to_real]
    rfl
  simp_rw [HE,mul_left_comm (z _) 96,← Finset.mul_sum]
  linarith
end M06.Bridge
