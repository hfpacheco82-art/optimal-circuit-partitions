import TIR3PhysicalPortGraph
import AM13SplitOptimum

open Finset
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V80 TIR2.V88.Separators TIR2.AM13.Tree TIR3.PhysicalPortGraph

namespace TIR3.NumberingRoundtrip
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

/-- The split graph's numbering uses the very same three ports as the
original point signatures, so no relabelling of occurrences is needed. -/
noncomputable def fromLabelling : Numbering (adj := Adjacent G) where
  nbr := other L
  inject := other_injective L
  adjNbr := by
    intro u v
    simpa [physical] using (physical_neighbor_iff L (fun _ => True) u v)

theorem port_roundtrip (v : V) (j : Fin 3) :
    (numberedLabelling (fromLabelling L)).port v j = L.port v j :=
  G.simple ((port_ends (fromLabelling L) v j).trans (port_ends_exact L v j).symm)

theorem labelling_roundtrip : numberedLabelling (fromLabelling L) = L := by
  have H : (numberedLabelling (fromLabelling L)).port = L.port := by
    funext v
    exact Function.Embedding.ext (port_roundtrip L v)
  have extL (x y : Labelling G) (h : x.port = y.port) : x = y := by
    rcases x with ⟨p,hp⟩
    rcases y with ⟨q,hq⟩
    change p = q at h
    subst q
    rfl
  exact extL _ _ H

end TIR3.NumberingRoundtrip

#print axioms TIR3.NumberingRoundtrip.labelling_roundtrip
