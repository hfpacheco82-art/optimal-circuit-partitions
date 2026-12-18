import AM13Reindex

open Finset
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99.AM11 TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13

namespace TIR3.ArticleDefinitions
noncomputable section
open Classical

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (e : E)

def admissible (s t : V) (owner : (V × Fin 4) → I) (m : I → V → Mask) (passage : I) : Prop :=
  (∀ i p, p ∈ toPointSet (m i) ↔ owner p = i) ∧
  (∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i))) ∧
  (∀ i, halfAt L s e (m i) = if i = passage then 1 else 0) ∧
  ∀ i, halfAt L t e (m i) = if i = passage then 1 else 0

theorem canonical_admissible (s t : V) (st : s ≠ t)
    (he : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) :
    admissible L e s t canonOwn canonMask none := by
  refine ⟨canon_spec,arbitrary_canonical_open_circuit L e st he bc,?_,?_⟩
  · intro a
    cases a with
    | none =>
      have hs : s ∈ G.ends e := by rw [he]; simp
      simpa [canonMask,partitionCols] using halfAt_stars L s e hs
    | some w => simpa [canonMask,partitionCols] using halfAt_trio L s e w
  · intro a
    cases a with
    | none =>
      have ht : t ∈ G.ends e := by rw [he]; simp
      simpa [canonMask,partitionCols] using halfAt_stars L t e ht
    | some w => simpa [canonMask,partitionCols] using halfAt_trio L t e w

#print axioms canonical_admissible
end
end TIR3.ArticleDefinitions
