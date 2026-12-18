import AM13Cube

namespace TIR2.AM13.Article
open scoped symmDiff

noncomputable section
open Classical

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/-- The subset representation really is the usual Boolean binary cube. -/
def coordinateEquiv : (I → Bool) ≃ Finset I where
  toFun x := Finset.univ.filter fun i => x i = true
  invFun A i := decide (i ∈ A)
  left_inv x := by
    funext i
    cases hi : x i <;> simp [hi]
  right_inv A := by ext i; simp

def hamming (x y : I → Bool) : ℕ := (Finset.univ.filter fun i => x i ≠ y i).card

theorem hamming_eq_symmetricDifference (x y : I → Bool) :
    hamming x y = ((coordinateEquiv x) ∆ (coordinateEquiv y)).card := by
  unfold hamming
  congr 1
  ext i
  simp only [coordinateEquiv, Equiv.coe_fn_mk,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_symmDiff]
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy]

/-- The physical family is a scaled isometric embedding of Boolean vectors,
not just a family with the same cardinality. -/
theorem boolean_cube_of_hamming (P : Finset I → CP07V98.Partition Ω) (h : Cube P) :
    Function.Injective (P ∘ coordinateEquiv) ∧
    ∀ x y, CP07V98.radius ((P ∘ coordinateEquiv) x) ((P ∘ coordinateEquiv) y) =
      (2 * hamming x y : ℝ) :=
  ⟨h.injective.comp coordinateEquiv.injective, fun x y => by
    rw [hamming_eq_symmetricDifference]; exact h.scaledHamming _ _⟩

#print axioms coordinateEquiv
#print axioms hamming_eq_symmetricDifference
#print axioms boolean_cube_of_hamming
end
end TIR2.AM13.Article
