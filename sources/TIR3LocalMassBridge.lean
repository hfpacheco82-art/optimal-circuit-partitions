import TIR3LocalMass
import TIR3ActiveMass

open scoped BigOperators
open TIR2.V87
namespace TIR3.LocalMassBridge

variable {I : Type*} [Fintype I]

def allowed (k : Fin 16) : Prop :=
  k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 10 ∨ k = 12

def atom (k l : Fin 16) : ℕ := if k = l then 1 else 0

def stencil (k : Fin 16) : Fin 7 → ℕ
  | 0 => atom k 1 + atom k 7
  | 1 => atom k 2 + atom k 6 + atom k 7 + atom k 10
  | 2 => atom k 4 + atom k 6 + atom k 7 + atom k 12
  | 3 => atom k 8 + atom k 10 + atom k 12
  | 4 => atom k 2 + atom k 4 + atom k 8
  | 5 => atom k 1 + atom k 4 + atom k 6 + atom k 8 + atom k 10
  | 6 => atom k 1 + atom k 2 + atom k 6 + atom k 8 + atom k 12

def incidence (k : Fin 16) : Fin 7 → ℕ :=
  Fin.append (fun j : Fin 4 => bit k j.val) (fun j : Fin 3 => flag k j)

instance allowedDec (k : Fin 16) : Decidable (allowed k) := by
  unfold allowed; infer_instance

theorem stencil_correct : ∀ (k : Fin 16) (j : Fin 7), allowed k → incidence k j = stencil k j := by decide

noncomputable def bucket (m : I → Fin 16) (z : I → ℝ) (k : Fin 16) : ℝ :=
  ∑ i, z i * (atom (m i) k : ℝ)

theorem bucket_nonnegative (m : I → Fin 16) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (k : Fin 16) : 0 ≤ bucket m z k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (Nat.cast_nonneg _)

theorem supported_stencil (m : I → Fin 16) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, 0 < z i → allowed (m i)) (j : Fin 7) :
    (∑ i, z i * (incidence (m i) j : ℝ)) = ∑ i, z i * (stencil (m i) j : ℝ) := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (hz i).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul]
  · rw [stencil_correct (m i) j (hs i h)]

theorem weighted_stencil (m : I → Fin 16) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, 0 < z i → allowed (m i)) :
    let b := bucket m z
    let B (j : Fin 4) := ∑ i, z i * (bit (m i) j.val : ℝ)
    let F (j : Fin 3) := ∑ i, z i * (flag (m i) j : ℝ)
    B 0 = b 1 + b 7 ∧ B 1 = b 2 + b 6 + b 7 + b 10 ∧
    B 2 = b 4 + b 6 + b 7 + b 12 ∧ B 3 = b 8 + b 10 + b 12 ∧
    F 0 = b 2 + b 4 + b 8 ∧ F 1 = b 1 + b 4 + b 6 + b 8 + b 10 ∧
    F 2 = b 1 + b 2 + b 6 + b 8 + b 12 := by
  have H := supported_stencil m z hz hs
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | simpa only [stencil,bucket,Nat.cast_add,mul_add,Finset.sum_add_distrib] using H 0
    | simpa only [stencil,bucket,Nat.cast_add,mul_add,Finset.sum_add_distrib] using H 1
    | simpa only [stencil,bucket,Nat.cast_add,mul_add,Finset.sum_add_distrib] using H 2
    | simpa only [stencil,bucket,Nat.cast_add,mul_add,Finset.sum_add_distrib] using H 3
    | simpa only [stencil,bucket,Nat.cast_add,mul_add,Finset.sum_add_distrib] using H 4
    | simpa only [stencil,bucket,Nat.cast_add,mul_add,Finset.sum_add_distrib] using H 5
    | simpa only [stencil,bucket,Nat.cast_add,mul_add,Finset.sum_add_distrib] using H 6

theorem physical_bucket_chart (m : I → Fin 16) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, 0 < z i → allowed (m i))
    (cover : ∀ j : Fin 4, (∑ i, z i * (bit (m i) j.val : ℝ)) = 1)
    (T0 : (∑ i, z i * (flag (m i) 0 : ℝ)) = 1) :
    let b := bucket m z
    let F (j : Fin 3) := ∑ i, z i * (flag (m i) j : ℝ)
    (F 1 = 1 ∧ F 2 = 1 →
      b 1 = 0 ∧ b 2 = 0 ∧ b 4 = 0 ∧ b 6 = 0 ∧
        b 7 = 1 ∧ b 8 = 1 ∧ b 10 = 0 ∧ b 12 = 0) ∧
    (F 1 = 1 →
      b 1 = b 12 ∧ b 2 = b 12 ∧ b 4 = 0 ∧ b 6 = 0 ∧ b 7 = 1 - b 12 ∧
      b 8 = 1 - b 12 ∧ b 10 = 0 ∧ b 12 = (F 2 - 1) / 2 ∧ b 12 ∈ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨B0,B1,B2,B3,F0,F1,F2⟩ := weighted_stencil m z hz hs
  have E0 := B0.symm.trans (cover 0)
  have E1 := B1.symm.trans (cover 1)
  have E2 := B2.symm.trans (cover 2)
  have E3 := B3.symm.trans (cover 3)
  have FT := F0.symm.trans T0
  refine ⟨?_,?_⟩
  · rintro ⟨h1,h2⟩
    exact TIR3.LocalMass.no_double_at_fully_tight _ _ _ _ _ _ _ _ E0 E1 E2 E3 FT
      (bucket_nonnegative m z hz 6) (bucket_nonnegative m z hz 10) (bucket_nonnegative m z hz 12)
      (F1.symm.trans h1) (F2.symm.trans h2)
  · intro h
    rw [F2]
    exact TIR3.LocalMass.one_free_incidence _ _ _ _ _ _ _ _ E0 E1 E2 E3 FT
      (bucket_nonnegative m z hz 6) (bucket_nonnegative m z hz 10) (bucket_nonnegative m z hz 12)
      (bucket_nonnegative m z hz 8) (F1.symm.trans h)

end TIR3.LocalMassBridge

#print axioms TIR3.LocalMassBridge.weighted_stencil

#print axioms TIR3.LocalMassBridge.physical_bucket_chart
