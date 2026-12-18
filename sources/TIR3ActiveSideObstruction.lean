import TIR3ActiveSTPaths

open TIR2.V88.Separators

namespace TIR3.ActiveSideObstruction
variable {V : Type*}

/-- The two sides of a separating pair cannot both be represented in a
vertex-deletion-connected support if the surviving pole has no active
edge into the first side. The statement exposes the path invariant needed
at a duplicated edge of the cell decomposition. -/
theorem cannot_cross (A : V → V → Prop) (P S : V → Prop) (u v a b : V)
    (connected : Conn A (fun x => P x ∧ x ≠ u))
    (Sa : S a) (nSb : ¬ S b)
    (Pa : P a) (Pb : P b) (au : a ≠ u) (bu : b ≠ u)
    (exclude_v : ¬ S v)
    (sides : ∀ x y, x ≠ u → y ≠ u → x ≠ v → y ≠ v → A x y → S x → S y)
    (no_to_pole : ∀ x, S x → ¬ A x v) : False := by
  have Pth := connected a b ⟨Pa,au⟩ ⟨Pb,bu⟩
  apply nSb
  apply reach_closed A Pth Sa
  rintro x y ⟨hx,hy,hxy⟩ sx
  have xv : x ≠ v := fun h => exclude_v (h ▸ sx)
  have yv : y ≠ v := fun h => no_to_pole x sx (h ▸ hxy)
  exact sides x y hx.2 hy.2 xv yv hxy sx

end TIR3.ActiveSideObstruction
#print axioms TIR3.ActiveSideObstruction.cannot_cross
