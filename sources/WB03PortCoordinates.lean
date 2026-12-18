import CP07V99LocalEncoding
open TIR2.V57.Geometry TIR2.Amigo05.V70
namespace TIR2.CP07.V99.WB03
private theorem xor_back : ∀ a b t : Bool, xor a (xor b (xor a (xor b t))) = t := by decide
/-- The inverse adjusts the independently chosen corner bit as well as permuting flags. -/
def permutedCoordinates (s : Fin 3 ≃ Fin 3) : Mask ≃ ((Fin 3 → Bool) × Bool) where
  toFun m := (fun j => flagAt m (s j), selected m (s 2).castSucc)
  invFun u := localCoordinates.symm
    (fun j => u.1 (s.symm j), xor (u.1 2) (xor (u.1 (s.symm 2)) u.2))
  left_inv := by
    intro m
    apply localCoordinates.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext j
      simp [localCoordinates]
    · change xor (flagAt m (s 2)) (xor (flagAt m (s (s.symm 2))) (selected m (s 2).castSucc)) = selected m 2
      rw [s.apply_symm_apply,selected_corner m (s 2),xor_back]
  right_inv := by
    rintro ⟨f,t⟩
    apply Prod.ext
    · funext j
      change flagAt (localCoordinates.symm _) (s j) = f j
      rw [localCoordinates_flags]
      simp
    · change selected (localCoordinates.symm _) (s 2).castSucc = t
      rw [selected_corner,localCoordinates_flags]
      simp only [s.symm_apply_apply]
      exact xor_back _ _ _
end TIR2.CP07.V99.WB03
