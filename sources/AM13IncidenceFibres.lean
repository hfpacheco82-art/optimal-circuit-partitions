import CP07V96Incidence

namespace TIR2.AM13
open TIR2.CP07.V96
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (l r : E → V) [Fintype (Components l r)]

/-- Translation by a witness of a parity vector gives the full fibre, not only its image. -/
def incidenceFibreEquiv (x : E → Bit) :
    {z : E → Bit // incidence l r z = incidence l r x} ≃ LinearMap.ker (incidence l r) where
  toFun z := ⟨z.val - x, by rw [LinearMap.mem_ker,map_sub,z.property,sub_self]⟩
  invFun v := ⟨v.val + x, by rw [map_add,LinearMap.mem_ker.mp v.property,zero_add]⟩
  left_inv z := Subtype.ext (sub_add_cancel z.val x)
  right_inv v := Subtype.ext (add_sub_cancel_right v.val x)

theorem incidence_fibre_card (y : V → Bit) (hy : y ∈ LinearMap.ker (componentSum l r)) :
    Nat.card {z : E → Bit // incidence l r z = y} =
      2 ^ (Fintype.card E - (Fintype.card V - Fintype.card (Components l r))) := by
  classical
  obtain ⟨x,hx⟩ := (incidence_range_eq_ker l r).symm ▸ hy
  subst y
  let K := LinearMap.ker (incidence l r)
  calc
    _ = Nat.card K := Nat.card_congr (incidenceFibreEquiv l r x)
    _ = Nat.card (Fin (Module.finrank Bit K) → Bit) := by
      exact Nat.card_congr ((Module.finBasis Bit K).equivFun.toEquiv)
    _ = _ := by
      have h := LinearMap.finrank_range_add_finrank_ker (incidence l r)
      rw [incidence_finrank l r,Module.finrank_fintype_fun_eq_card] at h
      rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
      change _ ^ Module.finrank Bit _ = _
      congr 1
      change _ + Module.finrank Bit K = _ at h
      omega

#print axioms incidence_fibre_card
end
end TIR2.AM13
