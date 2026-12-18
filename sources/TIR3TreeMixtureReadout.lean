import TIR3TreeConvexCover

open scoped BigOperators Classical
open TIR3.TreeConvexCover TIR3.TreePartitionExtract

namespace TIR3.TreeMixtureReadout
variable {V I : Type*} [Fintype I] [DecidableEq I]
variable (R : I → V → Prop)
set_option linter.unusedSectionVars false

def cut (P : Finset I) (u v : V) : Prop :=
  ¬ ∃ i ∈ P, R i u ∧ R i v

theorem counts (P : Finset I) (p : Partition R P) (u v : V) :
    (∑ i : I, if R i u ∧ ¬R i v ∧ i ∈ P then (1 : ℝ) else 0) =
      if cut R P u v then 1 else 0 := by
  obtain ⟨j,hj,ju⟩ := p.2 u
  have E (i : I) (hi : i ∈ (Finset.univ : Finset I)) :
      (if R i u ∧ ¬R i v ∧ i ∈ P then (1 : ℝ) else 0) =
        if i = j then (if ¬ R j v then 1 else 0) else 0 := by
    by_cases h : i = j
    · subst i; simp [hj,ju]
    · have n : ¬ (R i u ∧ ¬R i v ∧ i ∈ P) := fun ⟨hu,_,hp⟩ => h (p.1 i hp j hj u hu ju)
      simp [h,n]
  have c : cut R P u v ↔ ¬ R j v := by
    constructor
    · exact fun h k => h ⟨j,hj,ju,k⟩
    · rintro h ⟨i,hi,iu,iv⟩
      exact h (p.1 i hi j hj u iu ju ▸ iv)
  rw [Finset.sum_congr rfl E]
  simp [c]

theorem cut_mass {w : I → ℝ} {t : ℝ} {z : Finset I → ℝ}
    (mix : Mix R w t z) (u v : V) :
    (∑ P : Finset I, if cut R P u v then z P else 0) =
    (∑ i : I, if R i u ∧ ¬R i v then w i else 0) := by
  obtain ⟨nz,hP,total,m⟩ := mix
  have per (P : Finset I) : (if cut R P u v then z P else 0) =
      ∑ i : I, if R i u ∧ ¬R i v ∧ i ∈ P then z P else 0 := by
    rcases (nz P).eq_or_lt with hh|hh
    · simp [← hh]
    · have H := congrArg (fun x : ℝ => z P * x) (counts R P (hP P hh) u v)
      simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero] at H
      exact H.symm
  rw [Finset.sum_congr rfl (fun P _ => per P),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : R i u ∧ ¬R i v
  · simpa [h.1,h.2,marg] using m i
  · have H (P : Finset I) : ¬(R i u ∧ ¬R i v ∧ i ∈ P) := fun ⟨a,b,_⟩ => h ⟨a,b⟩
    simp [h,H]

theorem positive_member {w : I → ℝ} {t : ℝ} {z : Finset I → ℝ}
    (mix : Mix R w t z) {P : Finset I} (hp : 0 < z P) {i : I} (hi : i ∈ P) :
    0 < w i := by
  rw [← mix.2.2.2 i]
  have H := Finset.single_le_sum (s := Finset.univ)
    (f := fun Q : Finset I => if i ∈ Q then z Q else 0)
    (fun Q _ => by change 0 ≤ (if i ∈ Q then z Q else 0); split <;> simp [mix.1])
    (Finset.mem_univ P)
  exact hp.trans_le (by simpa only [hi,if_true,marg] using H)

end TIR3.TreeMixtureReadout

#print axioms TIR3.TreeMixtureReadout.cut_mass
#print axioms TIR3.TreeMixtureReadout.positive_member
