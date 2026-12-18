import M08V87Tight

namespace TIR2.V87

/-- Conversion between the formal 16-mask table and literal occurrence subsets. -/
def maskOf (b : Fin 4 → Bool) : Fin 16 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 8 else 0), by
    split_ifs <;> omega⟩

theorem bit_maskOf : ∀ (b : Fin 4 → Bool) (i : Fin 4),
    bit (maskOf b) i.val = if b i then 1 else 0 := by decide

def maskSubset {V : Type*} [DecidableEq V] (C : Finset (V × Fin 4)) (v : V) : Fin 16 :=
  maskOf (fun i => decide ((v,i) ∈ C))

theorem bit_maskSubset {V : Type*} [DecidableEq V]
    (C : Finset (V × Fin 4)) (v : V) (i : Fin 4) :
    bit (maskSubset C v) i.val = if (v,i) ∈ C then 1 else 0 := by
  simp [maskSubset,bit_maskOf]

theorem flag_maskSubset {V : Type*} [DecidableEq V]
    (C : Finset (V × Fin 4)) (v : V) (i : Fin 3) :
    flag (maskSubset C v) i =
      (Finset.univ.filter (fun j : Fin 4 => j.val ≠ i.val ∧ (v,j) ∈ C)).card % 2 := by
  unfold flag
  simp_rw [bit_maskSubset, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  simp

theorem mask_equal_of_bits : ∀ m n : Fin 16, (∀ i : Fin 4, bit m i.val = bit n i.val) → m = n := by decide

theorem maskSubset_injective {V : Type*} [DecidableEq V] :
    Function.Injective (maskSubset (V := V)) := by
  intro C D h
  ext a
  obtain ⟨v,i⟩ := a
  have hh := congrArg (fun M => bit (M v) i.val) h
  simp only [bit_maskSubset] at hh
  split_ifs at hh <;> simp_all

end TIR2.V87
