import TIR3LocalMassBridge

open scoped BigOperators
open TIR2.V87 TIR3.LocalMassBridge
namespace TIR3.LocalSupport

variable {I : Type*} [Fintype I]

theorem bucket_pos (m : I → Fin 16) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (i : I) (hi : 0 < z i) :
    0 < bucket m z (m i) := by
  classical
  have H := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => z j * (atom (m j) (m i) : ℝ))
    (fun j _ => mul_nonneg (hz j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
  exact hi.trans_le (by simpa [bucket,atom] using H)

def types (a b c k : Fin 16) : Prop :=
  k = 0 ∨ k = a ∨ k = b ∨ k = 7 ∨ k = 8 ∨ k = c

theorem chart (m : I → Fin 16) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, 0 < z i → allowed (m i))
    (cover : ∀ j : Fin 4, (∑ i, z i * (bit (m i) j.val : ℝ)) = 1)
    (T0 : (∑ i, z i * (flag (m i) 0 : ℝ)) = 1) :
    let b := bucket m z
    let F (j : Fin 3) := ∑ i, z i * (flag (m i) j : ℝ)
    ((F 1 = 1 ∧ F 2 = 1) → b 7 = 1 ∧ b 8 = 1 ∧
      ∀ i, 0 < z i → m i = 0 ∨ m i = 7 ∨ m i = 8) ∧
    (F 1 = 1 → ∃ x ∈ Set.Icc (0 : ℝ) 1, x = (F 2 - 1) / 2 ∧
        b 1 = x ∧ b 2 = x ∧ b 7 = 1 - x ∧ b 8 = 1 - x ∧ b 12 = x ∧
        (∀ i, 0 < z i → types 1 2 12 (m i))) ∧
    (F 2 = 1 → ∃ x ∈ Set.Icc (0 : ℝ) 1, x = (F 1 - 1) / 2 ∧
        b 1 = x ∧ b 4 = x ∧ b 7 = 1 - x ∧ b 8 = 1 - x ∧ b 10 = x ∧
        (∀ i, 0 < z i → types 1 4 10 (m i))) := by
  dsimp only
  obtain ⟨fully, left⟩ := physical_bucket_chart m z hz hs cover T0
  refine ⟨?_,?_,?_⟩
  · intro ht
    obtain ⟨h1,h2,h4,h6,h7,h8,h10,h12⟩ := fully ht
    refine ⟨h7,h8,fun i hi => ?_⟩
    have H := bucket_pos m z hz i hi
    rcases hs i hi with a|a|a|a|a|a|a|a|a <;> rw [a] at H ⊢
    all_goals first | tauto | linarith
  · intro ht
    obtain ⟨h1,h2,h4,h6,h7,h8,h10,h12,hr⟩ := left ht
    refine ⟨_,hr,h12,h1,h2,h7,h8,rfl,fun i hi => ?_⟩
    have H := bucket_pos m z hz i hi
    rcases hs i hi with a|a|a|a|a|a|a|a|a <;> rw [a] at H ⊢
    all_goals first | (simp [types]; done) | linarith
  · intro ht
    obtain ⟨B0,B1,B2,B3,F0,F1,F2⟩ := weighted_stencil m z hz hs
    have E0 := B0.symm.trans (cover 0)
    have E1 := B1.symm.trans (cover 1)
    have E2 := B2.symm.trans (cover 2)
    have E3 := B3.symm.trans (cover 3)
    have E4 := F0.symm.trans T0
    have E5 := F2.symm.trans ht
    have h6 : bucket m z 6 = 0 := by
      linarith [bucket_nonnegative m z hz 6, bucket_nonnegative m z hz 12]
    have h12 : bucket m z 12 = 0 := by
      linarith [bucket_nonnegative m z hz 6, bucket_nonnegative m z hz 12]
    have h2 : bucket m z 2 = 0 := by linarith
    refine ⟨bucket m z 10, ⟨bucket_nonnegative m z hz 10, by
      linarith [bucket_nonnegative m z hz 8]⟩, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · intro i hi
      have H := bucket_pos m z hz i hi
      rcases hs i hi with a|a|a|a|a|a|a|a|a <;> rw [a] at H ⊢
      all_goals first | (simp [types]; done) | linarith

end TIR3.LocalSupport

#print axioms TIR3.LocalSupport.bucket_pos
#print axioms TIR3.LocalSupport.chart
