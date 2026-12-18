import TIR3RootedExploration
import AM13Colour

namespace TIR3.PaletteLocalBridge
open Finset SimpleGraph
open TIR2.AM13.Colour
open TIR2.Amigo05.V70

variable {C : Type*} [DecidableEq C]

/-- At a four-colour vertex any two distinct incidence labels cover the
entire palette. No graph hypothesis is used in this local assertion. -/
theorem four_colour_cover (w : Fin 4 → C) (hfour : (palette w).card = 4)
    {i j : Fin 3} (hij : i ≠ j) : palette w ⊆ active w i ∪ active w j := by
  have hh : (univ.image w).card = (univ : Finset (Fin 4)).card := by simpa [palette] using hfour
  have hw := card_image_iff.mp hh
  have inj (a : Fin 3) : Set.InjOn w (row a : Set (Fin 4)) :=
    fun _ _ _ _ h => hw (mem_univ _) (mem_univ _) h
  rw [active_distinct w i (inj i), active_distinct w j (inj j)]
  intro c hc
  obtain ⟨x, _, rfl⟩ := mem_image.mp hc
  by_cases hx : x.val = i.val
  · have hnx : x.val ≠ j.val := fun h => hij (Fin.ext (hx.symm.trans h))
    exact mem_union_right _ (mem_image_of_mem w ((row_mem _ _).mpr hnx))
  · exact mem_union_left _ (mem_image_of_mem w ((row_mem _ _).mpr hx))

variable {V : Type*}

/-- A nonempty set closed under adjacency in a connected graph is the
whole vertex set. Used for the noncubic-component step and the closed
component rigidity argument, with different physical closure premises. -/
theorem adjacency_closed (G : SimpleGraph V) (hc : G.Connected)
    (P : V → Prop) {r : V} (hr : P r)
    (next : ∀ {u v}, G.Adj u v → P u → P v) :
    ∀ v, P v := by
  have transfer {a b : V} (w : G.Walk a b) : P a → P b := by
    induction w with
    | nil => exact id
    | cons h w ih => exact fun hh => ih (next h hh)
  intro v
  obtain ⟨w⟩ := hc r v
  exact transfer w hr

/-- If every vertex of a component of a spanning subgraph uses the full
ambient degree, the component is closed in the ambient graph. An absent
opening edge precludes this when the ambient graph is connected. -/
theorem component_has_degree_drop [Fintype V] [DecidableEq V]
    (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (hc : G.Connected) (hsub : J ≤ G) (r : V) {s t : V}
    (openG : G.Adj s t) (openJ : ¬ J.Adj s t) :
    ∃ v, J.Reachable r v ∧ J.degree v < G.degree v := by
  classical
  have hnbr (v : V) : J.neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    exact (G.mem_neighborFinset v w).mpr (hsub ((J.mem_neighborFinset v w).mp hw))
  by_contra! h
  have hfull (v : V) (hv : J.Reachable r v) :
      J.neighborFinset v = G.neighborFinset v := by
    apply eq_of_subset_of_card_le (hnbr v)
    simpa only [G.card_neighborFinset_eq_degree, J.card_neighborFinset_eq_degree]
      using h v hv
  have allv : ∀ v, J.Reachable r v :=
    adjacency_closed G hc (J.Reachable r) (SimpleGraph.Reachable.refl r) (by
      intro u v huv hu
      apply hu.trans
      apply SimpleGraph.Adj.reachable
      apply (J.mem_neighborFinset u v).mp
      rw [hfull u hu]
      exact (G.mem_neighborFinset u v).mpr huv)
  apply openJ
  apply (J.mem_neighborFinset s t).mp
  rw [hfull s (allv s)]
  exact (G.mem_neighborFinset s t).mpr openG

/-- With four distinct colours all three incidence rows are tricoloured. -/
theorem four_colour_active_card (w : Fin 4 → C) (hfour : (palette w).card = 4)
    (i : Fin 3) : (active w i).card = 3 := by
  have hh : (univ.image w).card = (univ : Finset (Fin 4)).card := by simpa [palette] using hfour
  have hw := card_image_iff.mp hh
  have hi : Set.InjOn w (row i : Set (Fin 4)) :=
    fun _ _ _ _ h => hw (mem_univ _) (mem_univ _) h
  rw [active_distinct w i hi, card_image_of_injOn hi, row_size]

end TIR3.PaletteLocalBridge

#print axioms TIR3.PaletteLocalBridge.four_colour_cover
#print axioms TIR3.PaletteLocalBridge.adjacency_closed

#print axioms TIR3.PaletteLocalBridge.component_has_degree_drop
#print axioms TIR3.PaletteLocalBridge.four_colour_active_card
