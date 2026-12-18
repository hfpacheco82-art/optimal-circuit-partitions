import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Convex.Topology

/-! Walsh transform on (Z/2)^h.
The transform is unnormalized and the inverse formula carries the factor n. -/
namespace TIR2.Walsh
open scoped BigOperators
noncomputable section

abbrev G (h : ℕ) := Fin h → ZMod 2

def dot {h : ℕ} (a x : G h) : ZMod 2 := ∑ i, a i * x i

def bitSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

def chi {h : ℕ} (a x : G h) : ℝ := bitSign (dot a x)

def hat {h : ℕ} (p : G h → ℝ) (a : G h) : ℝ := ∑ x, p x * chi a x

theorem bitSign_add (a b : ZMod 2) : bitSign (a+b) = bitSign a * bitSign b := by
  have two_zero : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  fin_cases a <;> fin_cases b <;> norm_num [bitSign, Fin.isValue, two_zero]
  exact two_zero

theorem dot_add {h : ℕ} (a x y : G h) : dot a (x+y) = dot a x + dot a y := by
  simp [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem chi_add {h : ℕ} (a x y : G h) : chi a (x+y) = chi a x * chi a y := by
  simp only [chi, dot_add, bitSign_add]

theorem chi_symm {h : ℕ} (a x : G h) : chi a x = chi x a := by
  simp only [chi, dot, mul_comm]

@[simp] theorem chi_zero {h : ℕ} (a : G h) : chi a 0 = 1 := by
  simp [chi, dot, bitSign]

@[simp] theorem zero_chi {h : ℕ} (a : G h) : chi 0 a = 1 := by
  rw [chi_symm, chi_zero]

theorem chi_cases {h : ℕ} (a x : G h) : chi a x = 1 ∨ chi a x = -1 := by
  classical
  by_cases H : dot a x = 0
  · exact Or.inl (if_pos H)
  · exact Or.inr (if_neg H)

@[simp] theorem abs_chi {h : ℕ} (a x : G h) : |chi a x| = 1 := by
  rcases chi_cases a x with H | H <;> simp [H]

theorem exists_chi_neg {h : ℕ} {a : G h} (ha : a ≠ 0) : ∃ x, chi a x = -1 := by
  classical
  have E : ∃ i, a i ≠ 0 := by
    by_contra! hcon
    exact ha (funext hcon)
  obtain ⟨i, hi⟩ := E
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  have hd : dot a (fun j => if i = j then 1 else 0) = a i := by
    simp [dot, mul_ite, Finset.sum_ite_eq]
  simp [chi, hd, bitSign, hi]

theorem sum_chi {h : ℕ} (a : G h) :
    ∑ x, chi a x = if a = 0 then (Fintype.card (G h) : ℝ) else 0 := by
  classical
  split_ifs with ha
  · simp [ha]
  · obtain ⟨u, hu⟩ := exists_chi_neg ha
    have H := Equiv.sum_comp (Equiv.addRight u) (chi a)
    change (∑ x, chi a (x+u)) = ∑ x, chi a x at H
    simp only [chi_add, hu, mul_neg_one, Finset.sum_neg_distrib] at H
    linarith

theorem add_self_eq_zero {h : ℕ} (a : G h) : a+a = 0 := by
  ext i
  change a i + a i = 0
  have H (c : ZMod 2) : c+c = 0 := by
    rw [← two_mul]
    rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]
  exact H _

theorem add_eq_zero_iff_eq {h : ℕ} (x y : G h) : x+y = 0 ↔ x=y := by
  constructor
  · intro H
    calc
      x = x+(y+y) := by rw [add_self_eq_zero, add_zero]
      _ = (x+y)+y := (add_assoc _ _ _).symm
      _ = y := by rw [H, zero_add]
  · rintro rfl
    exact add_self_eq_zero _

theorem orthogonality {h : ℕ} (x y : G h) :
    ∑ a, chi a x * chi a y = if x=y then (Fintype.card (G h) : ℝ) else 0 := by
  classical
  simp_rw [← chi_add, chi_symm _ (x+y)]
  simp only [sum_chi, add_eq_zero_iff_eq]

theorem inversion {h : ℕ} (p : G h → ℝ) (x : G h) :
    ∑ a, hat p a * chi a x = (Fintype.card (G h) : ℝ) * p x := by
  classical
  simp only [hat, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orthogonality, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), mul_comm]

@[simp] theorem hat_zero {h : ℕ} (p : G h → ℝ) : hat p 0 = ∑ x, p x := by
  simp [hat]

theorem card_G (h : ℕ) : Fintype.card (G h) = 2^h := by
  simp [G, Fintype.card_pi, ZMod.card]


local instance subgroupFintype {h : ℕ} (L : AddSubgroup (G h)) : Fintype L := Fintype.ofFinite _

/-- The probability vector of the coset u+L, expressed as a sum of point masses. -/
def affineUniform {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (x : G h) : ℝ :=
  (∑ v : L, if u + (v : G h) = x then (1:ℝ) else 0) / Fintype.card L

/-- The annihilator as a finset, including the zero frequency. -/
def ann {h : ℕ} (L : AddSubgroup (G h)) : Finset (G h) := by
  classical
  exact
    Finset.univ.filter (fun a => ∀ v : L, chi a v = 1)

@[simp] theorem mem_ann {h : ℕ} (L : AddSubgroup (G h)) (a : G h) :
    a ∈ ann L ↔ ∀ v : L, chi a v = 1 := by
  classical
  simp [ann]

theorem sum_chi_subgroup {h : ℕ} (L : AddSubgroup (G h)) (a : G h) :
    ∑ v : L, chi a v = if a ∈ ann L then (Fintype.card L : ℝ) else 0 := by
  classical
  split_ifs with ha
  · have H := (mem_ann L a).mp ha
    simp [H]
  · have hz : ∃ v : L, chi a v = -1 := by
      have hh : ¬ (∀ v : L, chi a v = 1) := fun H => ha ((mem_ann L a).mpr H)
      push_neg at hh
      obtain ⟨v, hv⟩ := hh
      exact ⟨v, (chi_cases a v).resolve_left hv⟩
    obtain ⟨v, hv⟩ := hz
    have H := Equiv.sum_comp (Equiv.addRight v) (fun u : L => chi a u)
    change (∑ u : L, chi a (↑(u+v))) = ∑ u : L, chi a u at H
    simp only [AddSubgroup.coe_add, chi_add, hv, mul_neg_one, Finset.sum_neg_distrib] at H
    linarith

@[simp] theorem affineUniform_origin {h : ℕ} (u : G h) (L : AddSubgroup (G h)) :
    affineUniform u L u = 1 / Fintype.card L := by
  classical
  unfold affineUniform
  congr 1
  have H (v : L) : u+(v : G h)=u ↔ v=0 := by
    constructor
    · intro he
      apply Subtype.ext
      exact add_left_cancel (he.trans (add_zero u).symm)
    · rintro rfl
      simp
  simp [H]

theorem affineUniform_nonneg {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (x : G h) :
    0 ≤ affineUniform u L x := by
  unfold affineUniform
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  · positivity

theorem affineUniform_support {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (x : G h)
    (hx : ¬∃ v : L, u+(v : G h)=x) : affineUniform u L x = 0 := by
  classical
  push_neg at hx
  simp [affineUniform, hx]

theorem sum_affineUniform {h : ℕ} (u : G h) (L : AddSubgroup (G h)) :
    ∑ x, affineUniform u L x = 1 := by
  classical
  simp only [affineUniform, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card L ≠ 0))

theorem hat_affineUniform {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (a : G h) :
    hat (affineUniform u L) a = if a ∈ ann L then chi a u else 0 := by
  classical
  unfold hat affineUniform
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul, ite_mul, one_mul, zero_mul,
    ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, chi_add, ← Finset.mul_sum,
    sum_chi_subgroup]
  split_ifs
  · exact mul_div_cancel_right₀ _ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card L ≠ 0))
  · simp

theorem sum_abs_hat_affineUniform {h : ℕ} (u : G h) (L : AddSubgroup (G h)) :
    ∑ a, |hat (affineUniform u L) a| = ((ann L).card : ℝ) := by
  classical
  simp only [hat_affineUniform, apply_ite abs, abs_chi, abs_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have E : (Finset.univ.filter (fun a => a ∈ ann L)) = ann L := by
    ext a
    simp
  rw [E]

theorem card_ann_eq_ratio {h : ℕ} (L : AddSubgroup (G h)) :
    ((ann L).card : ℝ) = (Fintype.card (G h) : ℝ) / Fintype.card L := by
  classical
  have H := inversion (affineUniform (0 : G h) L) 0
  simp only [chi_zero, mul_one, affineUniform_origin, mul_one_div] at H
  have HH (a : G h) : hat (affineUniform 0 L) a = |hat (affineUniform 0 L) a| := by
    simp only [hat_affineUniform, chi_zero]
    split_ifs <;> norm_num
  conv_lhs at H =>
    arg 2
    intro a
    rw [HH a]
  rwa [sum_abs_hat_affineUniform] at H

def nonzeroMass {h : ℕ} (p : G h → ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.erase 0, |hat p a|

theorem nonzeroMass_of_probability {h : ℕ} (p : G h → ℝ) (hp : ∑ x, p x = 1) :
    nonzeroMass p + 1 = ∑ a, |hat p a| := by
  classical
  simpa [nonzeroMass, hp] using
    Finset.sum_erase_add (Finset.univ : Finset (G h)) (fun a => |hat p a|) (Finset.mem_univ 0)

theorem affineUniform_nonzeroMass {h : ℕ} (u : G h) (L : AddSubgroup (G h)) :
    nonzeroMass (affineUniform u L) = (Fintype.card (G h) : ℝ) / Fintype.card L - 1 := by
  have H := nonzeroMass_of_probability (affineUniform u L) (sum_affineUniform u L)
  rw [sum_abs_hat_affineUniform, card_ann_eq_ratio] at H
  linarith

theorem hat_eq_chi_on_ann {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (p : G h → ℝ)
    (hp : ∑ x, p x = 1)
    (hs : ∀ x, (¬∃ v : L, u+(v : G h)=x) → p x = 0)
    (a : G h) (ha : a ∈ ann L) : hat p a = chi a u := by
  classical
  unfold hat
  calc
    _ = ∑ x, p x * chi a u := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : ∃ v : L, u+(v : G h)=x
      · obtain ⟨v, rfl⟩ := hx
        rw [chi_add, (mem_ann L a).mp ha v, mul_one]
      · simp [hs x hx]
    _ = _ := by rw [← Finset.sum_mul, hp, one_mul]

/-- The minimization on each affine coset has a uniform optimizer. This statement
concerns the spectral objective; the external passage to query margin uses v45.3. -/
theorem affineMinimum {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (p : G h → ℝ)
    (hp : ∑ x, p x = 1)
    (hs : ∀ x, (¬∃ v : L, u+(v : G h)=x) → p x = 0) :
    (Fintype.card (G h) : ℝ) / Fintype.card L - 1 ≤ nonzeroMass p := by
  classical
  have H : ((ann L).card : ℝ) ≤ ∑ a, |hat p a| := calc
    _ = ∑ a ∈ ann L, |hat p a| := by
      symm
      exact (Finset.sum_congr rfl (fun a ha => by
        rw [hat_eq_chi_on_ann u L p hp hs a ha, abs_chi])).trans (by simp)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  rw [card_ann_eq_ratio, ← nonzeroMass_of_probability p hp] at H
  linarith

/-- The probability simplex extended by zero off the given set. -/
def probabilityOn {h : ℕ} (V : Finset (G h)) : Set (G h → ℝ) :=
  stdSimplex ℝ (G h) ∩ {p | ∀ x ∉ V, p x = 0}

theorem mem_probabilityOn {h : ℕ} (V : Finset (G h)) (p : G h → ℝ) :
    p ∈ probabilityOn V ↔ (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ x ∉ V, p x = 0) := by
  exact and_assoc

theorem isCompact_probabilityOn {h : ℕ} (V : Finset (G h)) :
    IsCompact (probabilityOn V) := by
  apply (isCompact_stdSimplex (G h)).inter_right
  have E : {p : G h → ℝ | ∀ x ∉ V, p x = 0} =
      ⋂ x : {x : G h // x ∉ V}, {p | p x = 0} := by
    ext p
    simp
  rw [E]
  exact isClosed_iInter (fun x => isClosed_eq (continuous_apply (x : G h)) continuous_const)

theorem probabilityOn_nonempty {h : ℕ} {V : Finset (G h)} (hV : V.Nonempty) :
    (probabilityOn V).Nonempty := by
  classical
  obtain ⟨v,hv⟩ := hV
  refine ⟨fun x => if x=v then 1 else 0, (mem_probabilityOn _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro x
    split_ifs <;> norm_num
  · simp
  · intro x hx
    by_cases h : x=v
    · exact (hx (h.symm ▸ hv)).elim
    · simp [h]

theorem continuous_hat {h : ℕ} (a : G h) : Continuous (fun p : G h → ℝ => hat p a) := by
  unfold hat
  exact continuous_finset_sum _ (fun x _ => (continuous_apply x).mul continuous_const)

theorem continuous_nonzeroMass {h : ℕ} : Continuous (nonzeroMass (h := h)) := by
  unfold nonzeroMass
  exact continuous_finset_sum _ (fun a _ => (continuous_hat a).abs)

theorem nonzeroMass_attains_min {h : ℕ} {V : Finset (G h)} (hV : V.Nonempty) :
    ∃ p ∈ probabilityOn V, ∀ q ∈ probabilityOn V, nonzeroMass p ≤ nonzeroMass q := by
  exact (isCompact_probabilityOn V).exists_isMinOn (probabilityOn_nonempty hV)
    continuous_nonzeroMass.continuousOn

theorem abs_sub_add_eq_two_max (b s : ℝ) :
    |b-s| + |b+s| = 2*max |b| |s| := by
  by_cases hm : 0 ≤ b-s <;> by_cases hp : 0 ≤ b+s
  · have hb : 0 ≤ b := by linarith
    have H : |s| ≤ b := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg hm, abs_of_nonneg hp, abs_of_nonneg hb, max_eq_left H]
    ring
  · have hs : s ≤ 0 := by linarith
    have H : |b| ≤ -s := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg hm, abs_of_nonpos (le_of_not_ge hp), abs_of_nonpos hs, max_eq_right H]
    ring
  · have hs : 0 ≤ s := by linarith
    have H : |b| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos (le_of_not_ge hm), abs_of_nonneg hp, abs_of_nonneg hs, max_eq_right H]
    ring
  · have hb : b ≤ 0 := by linarith
    have H : |s| ≤ -b := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos (le_of_not_ge hm), abs_of_nonpos (le_of_not_ge hp),
      abs_of_nonpos hb, max_eq_left H]
    ring

/-- The four coordinates of the difference from a point on the survivor segment. -/
def fourBlockNorm (b s : ℝ) : ℝ :=
  |(b-s)/2| + |(b+s)/2| + |(-b-s)/2| + |(-b+s)/2|

theorem fourBlockNorm_eq (b s : ℝ) :
    fourBlockNorm b s = 2*max |b| |s| := by
  rw [fourBlockNorm, show -b-s = -(b+s) by ring, show -b+s = -(b-s) by ring]
  simp only [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ = |b-s|+|b+s| := by ring
    _ = _ := abs_sub_add_eq_two_max b s

/-- The midpoint minimizes the ℓ1 discrepancy simultaneously in every block. -/
theorem midpoint_min_blocks {ι : Type*} (F : Finset ι) (b : ι → ℝ) :
    (∑ i ∈ F, fourBlockNorm (b i) 0) = 2*(∑ i ∈ F, |b i|) ∧
    ∀ s, (∑ i ∈ F, fourBlockNorm (b i) 0) ≤ ∑ i ∈ F, fourBlockNorm (b i) s := by
  have H (x : ℝ) : max |x| 0 = |x| := max_eq_left (abs_nonneg x)
  constructor
  · simp [fourBlockNorm_eq, H, Finset.mul_sum]
  · intro s
    apply Finset.sum_le_sum
    intro i hi
    simp only [fourBlockNorm_eq, abs_zero, H]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)

theorem omission_gain_spectral {h : ℕ} (x y : G h) :
    -2 * (∑ a ∈ Finset.univ.erase 0, chi a x * chi a y) =
      if x=y then -2*((Fintype.card (G h) : ℝ)-1) else 2 := by
  classical
  have H := Finset.sum_erase_add (Finset.univ : Finset (G h))
    (fun a => chi a x * chi a y) (Finset.mem_univ 0)
  rw [orthogonality] at H
  simp only [zero_chi, mul_one] at H
  split_ifs at H ⊢ <;> linarith

/-- Witness vector and survivor segment, blockwise. At b=±1 this is a
two element incidence vector, while t=1 and t=0 give T₀ and T₁. -/
def witnessBlock (b : ℝ) : Fin 4 → ℝ :=
  ![(1+b)/2,(1+b)/2,(1-b)/2,(1-b)/2]

def survivorBlock (t : ℝ) : Fin 4 → ℝ := ![t,1-t,t,1-t]

def blockScore (w v : Fin 4 → ℝ) : ℝ := ∑ i, w i * v i

theorem blockNorm_of_segment (b t : ℝ) :
    (∑ i, |witnessBlock b i - survivorBlock t i|) =
      fourBlockNorm b (2*t-1) := by
  simp [Fin.sum_univ_succ, witnessBlock, survivorBlock, fourBlockNorm]
  rw [show (1+b)/2-t = (b-(2*t-1))/2 by ring,
      show (1+b)/2-(1-t) = (b+(2*t-1))/2 by ring,
      show (1-b)/2-t = (-b-(2*t-1))/2 by ring,
      show (1-b)/2-(1-t) = (-b+(2*t-1))/2 by ring]
  ring

def omitWeights (b : ℝ) (i : Fin 4) : ℝ := 3-2*witnessBlock b i

theorem omission_block_gain (b c t : ℝ) :
    blockScore (omitWeights b) (witnessBlock c) - blockScore (omitWeights b) (survivorBlock t)
      = -2*b*c := by
  simp [blockScore, Fin.sum_univ_succ, omitWeights, witnessBlock, survivorBlock]
  ring

theorem omitWeights_ternary {h : ℕ} (a x : G h) (i : Fin 4) :
    omitWeights (chi a x) i = 1 ∨ omitWeights (chi a x) i = 3 := by
  rcases chi_cases a x with H | H <;> rw [H] <;> fin_cases i <;>
    norm_num [omitWeights, witnessBlock, Fin.isValue]

theorem omission_actual_gain {h : ℕ} (x y : G h) (t : ℝ) :
    (∑ a ∈ Finset.univ.erase 0,
       (blockScore (omitWeights (chi a x)) (witnessBlock (chi a y)) -
         blockScore (omitWeights (chi a x)) (survivorBlock t))) =
      if x=y then -2*((Fintype.card (G h) : ℝ)-1) else 2 := by
  simp_rw [omission_block_gain, mul_assoc]
  rw [← Finset.mul_sum]
  exact omission_gain_spectral x y

theorem witness_mixture {h : ℕ} (p : G h → ℝ) (a : G h) (hp : ∑ x, p x = 1)
    (i : Fin 4) : (∑ x, p x * witnessBlock (chi a x) i) = witnessBlock (hat p a) i := by
  fin_cases i <;> simp [witnessBlock, hat] <;>
    simp only [← mul_div_assoc, mul_add, mul_sub, mul_one, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hp]

theorem midpoint_walsh_min {h : ℕ} (p : G h → ℝ) (hp : ∑ x, p x = 1) :
    let discrepancy := fun t : ℝ => ∑ a ∈ Finset.univ.erase (0 : G h),
      ∑ i : Fin 4, |(∑ x, p x * witnessBlock (chi a x) i) - survivorBlock t i|
    discrepancy (1/2) = 2*nonzeroMass p ∧
    ∀ t, discrepancy (1/2) ≤ discrepancy t := by
  dsimp only
  simp_rw [witness_mixture p _ hp, blockNorm_of_segment]
  rw [show (2:ℝ)*(1/2)-1 = 0 by norm_num]
  obtain ⟨hl, hm⟩ := midpoint_min_blocks (Finset.univ.erase (0 : G h)) (hat p)
  exact ⟨hl, fun t => hm (2*t-1)⟩

/-- All active Walsh blocks have a common witness pattern on an affine coset.
The following weights use only 1, 2 and 3. -/
def affineWeights {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (a : G h) (i : Fin 4) : ℝ :=
  if a ∈ ann L then 1+2*witnessBlock (chi a u) i else 2

theorem affineWeights_ternary {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (a : G h) (i : Fin 4) :
    affineWeights u L a i = 1 ∨ affineWeights u L a i = 2 ∨ affineWeights u L a i = 3 := by
  unfold affineWeights
  split_ifs
  · rcases chi_cases a u with H | H <;> rw [H] <;> fin_cases i <;>
      norm_num [witnessBlock, Fin.isValue]
  · simp

theorem affine_block_gain {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (v : L) (a : G h) (t : ℝ) :
    blockScore (affineWeights u L a) (witnessBlock (chi a (u + v))) -
      blockScore (affineWeights u L a) (survivorBlock t) =
       if a ∈ ann L then 2 else 0 := by
  classical
  by_cases ha : a ∈ ann L
  · have H : chi a (u+v) = chi a u := by rw [chi_add, (mem_ann L a).mp ha, mul_one]
    rw [H, if_pos ha]
    rcases chi_cases a u with C | C <;>
      simp [affineWeights, ha, C, blockScore, Fin.sum_univ_succ, witnessBlock, survivorBlock] <;>
      ring
  · simp [affineWeights, ha, blockScore, Fin.sum_univ_succ, witnessBlock, survivorBlock]
    ring

theorem affine_actual_gain {h : ℕ} (u : G h) (L : AddSubgroup (G h)) (v : L) (t : ℝ) :
    (∑ a ∈ Finset.univ.erase (0 : G h),
      (blockScore (affineWeights u L a) (witnessBlock (chi a (u + v))) -
        blockScore (affineWeights u L a) (survivorBlock t))) =
       2*((Fintype.card (G h) : ℝ) / Fintype.card L - 1) := by
  classical
  have H := Finset.sum_erase_add (Finset.univ : Finset (G h))
    (fun a => if a ∈ ann L then (2:ℝ) else 0) (Finset.mem_univ 0)
  have he : (∑ a : G h, if a ∈ ann L then (2:ℝ) else 0) = 2*(Fintype.card (G h) : ℝ) / Fintype.card L := by
    calc
      (∑ a : G h, if a ∈ ann L then (2:ℝ) else 0) = (2:ℝ)*(ann L).card := by
        have E : (Finset.univ.filter (fun a => a ∈ ann L)) = ann L := by
          ext a
          simp
        simp only [← Finset.sum_filter, E, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := by rw [card_ann_eq_ratio, mul_div_assoc]
  have hzero : (0 : G h) ∈ ann L := by simp
  dsimp only at H
  rw [if_pos hzero, he, mul_div_assoc] at H
  simp_rw [affine_block_gain]
  linarith

def gapAtSegment {h : ℕ} (w : G h → Fin 4 → ℝ) (x : G h) (t : ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.erase (0 : G h),
    (blockScore (w a) (witnessBlock (chi a x)) - blockScore (w a) (survivorBlock t))

private theorem witness_deviation (b : ℝ) (i : Fin 4) :
    witnessBlock b i - survivorBlock (1/2) i =
      b * (witnessBlock 1 i - survivorBlock (1/2) i) := by
  fin_cases i <;> simp [witnessBlock, survivorBlock] <;> ring

private theorem score_deviation (b : ℝ) (w : Fin 4 → ℝ) :
    blockScore w (witnessBlock b) - blockScore w (survivorBlock (1/2)) =
       b * (blockScore w (witnessBlock 1) - blockScore w (survivorBlock (1/2))) := by
  simp only [blockScore, ←Finset.sum_sub_distrib, Finset.mul_sum, ←mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  rw [witness_deviation]
  ring

/-- For any weight vector the full set of Walsh witnesses cannot all have
strictly positive gain even against the midpoint of the two survivors. -/
theorem whole_family_obstructed {h : ℕ} (w : G h → Fin 4 → ℝ) :
    ∃ x, gapAtSegment w x (1/2) ≤ 0 := by
  classical
  by_contra! hcontra
  have H : ∑ x, gapAtSegment w x (1/2) = 0 := by
    unfold gapAtSegment
    have h (a x : G h) := score_deviation (chi a x) (w a)
    simp_rw [h]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a ha
    have hne := (Finset.mem_erase.mp ha).1
    rw [← Finset.sum_mul, sum_chi, if_neg hne, zero_mul]
  have hpos : 0 < ∑ x, gapAtSegment w x (1/2) :=
    Finset.sum_pos (fun i _ => hcontra i) ⟨0, Finset.mem_univ _⟩
  linarith

theorem proper_subset_cooperates {h : ℕ} (V : Finset (G h)) (x : G h) (hx : x ∉ V) :
    ∀ y ∈ V, ∀ t, gapAtSegment (fun a => omitWeights (chi a x)) y t = 2 := by
  classical
  intro y hy t
  unfold gapAtSegment
  have H : x ≠ y := fun he => hx (he.symm ▸ hy)
  rw [omission_actual_gain, if_neg H]

#print axioms whole_family_obstructed
#print axioms proper_subset_cooperates

#print axioms midpoint_walsh_min
#print axioms affineWeights_ternary
#print axioms affine_actual_gain

#print axioms blockNorm_of_segment
#print axioms omission_actual_gain
#print axioms witness_mixture

#print axioms fourBlockNorm_eq
#print axioms midpoint_min_blocks
#print axioms omission_gain_spectral

#print axioms nonzeroMass_attains_min
#print axioms orthogonality
#print axioms inversion
#print axioms card_G
#print axioms sum_affineUniform
#print axioms hat_affineUniform
#print axioms card_ann_eq_ratio
#print axioms affineUniform_nonzeroMass
#print axioms affineMinimum
end
end TIR2.Walsh
