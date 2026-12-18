import TIR3TricolourGraph

open Finset
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.CP07.V99 TIR2.AM13.Colour
open TIR3.TricolourGraph
namespace TIR3.OpeningColour
variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)

/-- The capacity theorem's opening hypothesis follows from a single possible
owner of a nonzero opening flag in the reconstructed cover, with no
assumption about which colour it is. -/
theorem singleton_from_passage (b : C)
    (onlyPassage : ∀ (v : {x : V // x ∈ S}) c, c ≠ b →
      q ∉ localActive L (reconstruct S (d c)) v.val)
    (v : {x : V // x ∈ S}) (i : Fin 3) (he : L.port v.val i = q) :
    (active (colour S d cv v) i).card ≤ 1 := by
  have hh : active (colour S d cv v) i ⊆ {b} := by
    intro c h
    apply mem_singleton.mpr
    by_contra hn
    have H := (TIR3.PhysicalColours.active_on_edge L S d cv v i c).mp h
    rw [he] at H
    exact onlyPassage v c hn H
  simpa only [card_singleton] using card_le_card hh

end TIR3.OpeningColour

#print axioms TIR3.OpeningColour.singleton_from_passage
