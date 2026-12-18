import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace TIR3.Denominator

theorem binary_rank_bound {I O : Type*} [Fintype I] [Fintype O]
    (col : I → O → ZMod 2) (hinj : Function.Injective col)
    (hn : ∀ i, col i ≠ 0) :
    Fintype.card I ≤ 2 ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range col)) - 1 := by
  classical
  let V := Submodule.span (ZMod 2) (Set.range col)
  let B := Module.finBasis (ZMod 2) V
  let lift (i : I) : V := ⟨col i, Submodule.subset_span ⟨i,rfl⟩⟩
  let coord (i : I) := B.equivFun (lift i)
  have hc : Function.Injective coord := fun _ _ h => hinj (congrArg Subtype.val (B.equivFun.injective h))
  have h0 (i : I) : coord i ≠ 0 := by
    intro hz
    have he : B.equivFun (lift i) = B.equivFun 0 := by simpa [coord] using hz
    exact hn i (congrArg Subtype.val (B.equivFun.injective he))
  let f (x : Option I) : Fin (Module.finrank (ZMod 2) V) → ZMod 2 :=
    x.elim 0 coord
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exfalso; exact h0 _ h.symm
    · exfalso; exact h0 _ h
    · exact congrArg some (hc h)
  have H := Fintype.card_le_of_injective f hf
  simp [Fintype.card_fun, ZMod.card] at H
  change Fintype.card I ≤ 2 ^ Module.finrank (ZMod 2) V - 1
  omega

#print axioms binary_rank_bound
end TIR3.Denominator
