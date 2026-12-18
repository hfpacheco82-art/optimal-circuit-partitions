import M08V87PartitionFiber
import M08V88Directions
import M08V88Closing
open scoped BigOperators
namespace TIR2.V87
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable {B : OpenIncidences V}
def Occ (M : V → Fin 16) : Finset (V × Fin 4) :=
  Finset.univ.filter (fun p => bit (M p.1) p.2.val=1)

def oddColumns (K : Finset (V × Fin 4)) : Finset (V → Fin 16) :=
  Finset.univ.filter (fun M => Odd (K ∩ Occ M).card)

def FullRows (L : SelectorMasks B) : Prop :=
  ∀ K : Finset (V × Fin 4),
    |(∑ M ∈ oddColumns K,L.U M) - (if Odd K.card then 1 else 0)| ≤ ∑ M ∈ oddColumns K,L.A M

theorem RawPartition.toSelector_full (P : RawPartition B C) (o : BipolarData B)
    (ht : flag (P.mask P.through B.left) 0 = 1 ∧ flag (P.mask P.through B.right) 0 = 1) :
    FullRows (P.toSelector o ht) := by
  classical
  intro K
  have H (p : V × Fin 4) : ∃! c : C, bit (P.mask c p.1) p.2.val=1 := by
    have d : ∀ (m : Fin 16) (i : Fin 4), bit m i.val = if bit m i.val=1 then 1 else 0 := by decide
    have h := P.cover p.1 p.2
    have hh : (Finset.univ.filter (fun c : C => bit (P.mask c p.1) p.2.val=1)).card=1 := by
      rw [Finset.card_filter]
      simp_rw [← d]
      exact h
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hh
    refine ⟨c,?_,?_⟩
    · have h : c ∈ Finset.univ.filter (fun c : C => bit (P.mask c p.1) p.2.val=1) := by simp [hc]
      exact (Finset.mem_filter.mp h).2
    · intro a ha
      have h : a ∈ (Finset.univ.filter (fun c : C => bit (P.mask c p.1) p.2.val=1)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
      simpa [hc] using h
  choose owner ho hu using H
  have hK (c : C) : K ∩ Occ (P.mask c) = K.filter (fun p => owner p = c) := by
    ext p
    have h : bit (P.mask c p.1) p.2.val=1 ↔ owner p=c := by
      exact ⟨fun h => (hu p c h).symm,fun h => h ▸ ho p⟩
    simp [Occ,h]
  let S : Finset C := Finset.univ.filter (fun c => Odd (K.filter (fun p => owner p = c)).card)
  have cond : Finset.univ.filter (fun c : C => Odd (K ∩ Occ (P.mask c)).card) = S := by
    ext c
    simp [S,hK]
  have aa : (∑ M∈oddColumns K,(P.toSelector o ht).A M) = ((S.erase P.through).card:ℝ) := by
    unfold oddColumns
    change (∑ M ∈ _, P.push P.wA M)=_
    rw [P.push_sum,cond]
    simp only [RawPartition.wA]
    have h : S.filter (fun c => c ≠ P.through) = S.erase P.through := by ext c; simp [and_comm]
    simp_rw [show ∀ c : C, (if c=P.through then (0:ℝ) else 1) = if c≠P.through then 1 else 0 from
      fun c => by by_cases h : c=P.through <;> simp [h]]
    rw [← Finset.sum_filter,h]
    simp
  have uu : (∑ M∈oddColumns K,(P.toSelector o ht).U M) = if P.through∈S then 1 else 0 := by
    unfold oddColumns
    change (∑ M ∈ _, P.push P.wU M)=_
    rw [P.push_sum,cond]
    simp [RawPartition.wU,Finset.sum_ite_eq']
  rw [aa,uu]
  exact TIR2.M08.V88.partition_local_absolute owner P.through K

section Mixture
variable {I : Type*} [Fintype I] [DecidableEq I]

def mixSelector (P : (I → Bool) → SelectorMasks B)
    (q : I → ℝ) (h0 : ∀ i,0≤q i) (h1 : ∀ i,q i≤1) : SelectorMasks B where
  A M := ∑ b : I → Bool, TIR2.M08.V88.weight q b * (P b).A M
  U M := ∑ b : I → Bool, TIR2.M08.V88.weight q b * (P b).U M
  A_nonnegative := fun M => Finset.sum_nonneg fun b _ =>
    mul_nonneg (TIR2.M08.V88.weight_nonneg q h0 h1 b) ((P b).A_nonnegative M)
  U_nonnegative := fun M => Finset.sum_nonneg fun b _ =>
    mul_nonneg (TIR2.M08.V88.weight_nonneg q h0 h1 b) ((P b).U_nonnegative M)
  closed_tight := by
    intro M h
    by_contra hn
    have hz (b : I → Bool) : (P b).A M=0 := by
      by_contra hg
      exact hn ((P b).closed_tight M (lt_of_le_of_ne ((P b).A_nonnegative M) (Ne.symm hg)))
    simp [hz] at h
  passage_tight := by
    intro M h
    by_contra hn
    have hz (b : I → Bool) : (P b).U M=0 := by
      by_contra hg
      exact hn ((P b).passage_tight M (lt_of_le_of_ne ((P b).U_nonnegative M) (Ne.symm hg)))
    simp [hz] at h
  unitU := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (P _).unitU, mul_one]; exact TIR2.M08.V88.weight_sum q
  occ_degree := by
    intro v i
    rw [← show ∑ b : I → Bool, TIR2.M08.V88.weight q b = 1 from TIR2.M08.V88.weight_sum q]
    simp_rw [← Finset.sum_add_distrib,← mul_add]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,(P _).occ_degree,mul_one]
  minority_degree := by
    intro v
    rw [← show ∑ b : I → Bool, TIR2.M08.V88.weight q b = 1 from TIR2.M08.V88.weight_sum q]
    simp_rw [← Finset.sum_add_distrib,← mul_add]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,(P _).minority_degree,mul_one]
  selector := by
    intro v i
    calc
      1 = ∑ b : I → Bool, TIR2.M08.V88.weight q b * 1 := by
        simp [TIR2.M08.V88.weight_sum]
      _ ≤ ∑ b : I → Bool, TIR2.M08.V88.weight q b *
        (∑ M ∈ Finset.univ.filter (fun M => flag (M v) i=1), ((P b).A M+(P b).U M)) :=
        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left ((P b).selector v i)
          (TIR2.M08.V88.weight_nonneg q h0 h1 b))
      _ = _ := by
        simp_rw [Finset.mul_sum,mul_add]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_add_distrib]

theorem mixSelector_full (P : (I → Bool) → SelectorMasks B) (hP : ∀ b, FullRows (P b))
    (q : I → ℝ) (h0 : ∀ i,0≤q i) (h1 : ∀ i,q i≤1) : FullRows (mixSelector P q h0 h1) := by
  intro K
  unfold mixSelector
  dsimp only
  rw [Finset.sum_comm (s := oddColumns K),Finset.sum_comm (s := oddColumns K)]
  simp_rw [← Finset.mul_sum]
  let e : ℝ := if Odd K.card then 1 else 0
  have he : (∑ b : I → Bool, TIR2.M08.V88.weight q b * e)=e := by rw [← Finset.sum_mul,TIR2.M08.V88.weight_sum,one_mul]
  change |(_ : ℝ)-e|≤_
  conv_lhs => rw [← he]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro b _
  have hb := TIR2.M08.V88.weight_nonneg q h0 h1 b
  rw [abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (hP b K) hb

def readExcess (L : SelectorMasks B) (v : V) (i : Fin 3) : ℝ :=
  ((∑ M ∈ Finset.univ.filter (fun M => flag (M v) i=1), (L.A M+L.U M))-1)/2

theorem mix_read (P : (I → Bool) → SelectorMasks B) (q : I → ℝ)
    (h0 : ∀ i,0≤q i) (h1 : ∀ i,q i≤1) (v : V) (i : Fin 3) :
    readExcess (mixSelector P q h0 h1) v i =
      ∑ b : I → Bool,TIR2.M08.V88.weight q b * readExcess (P b) v i := by
  simp only [readExcess,mixSelector]
  simp_rw [← Finset.sum_add_distrib,← mul_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,← mul_div_assoc]
  rw [← Finset.sum_div]
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,TIR2.M08.V88.weight_sum]

theorem realize_all_excesses (P : (I → Bool) → SelectorMasks B) (hP : ∀ b, FullRows (P b))
    (coord : I → V × Fin 3)
    (h : ∀ b i, readExcess (P b) (coord i).1 (coord i).2=TIR2.M08.V88.bits b i)
    (q : I → ℝ) (h0 : ∀ i,0≤q i) (h1 : ∀ i,q i≤1) :
    ∃ z : SelectorMasks B, FullRows z ∧ ∀ i, readExcess z (coord i).1 (coord i).2=q i := by
  refine ⟨mixSelector P q h0 h1,mixSelector_full P hP q h0 h1,?_⟩
  intro i
  rw [mix_read]
  simp_rw [h]
  exact TIR2.M08.V88.weight_marginal q i
end Mixture
end
end TIR2.V87
