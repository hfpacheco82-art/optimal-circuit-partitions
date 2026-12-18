import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Finset.Card

namespace TIR3.PalettePathProjection
open Finset SimpleGraph
variable {V C : Type*} [DecidableEq C]

def meetGraph (P : V → Prop) (pal : V → Finset C) : SimpleGraph {v // P v} where
  Adj u v := u ≠ v ∧ ∃ c ∈ pal u.val, c ∈ pal v.val
  symm := by rintro u v ⟨hne,c,ha,hb⟩; exact ⟨hne.symm,c,hb,ha⟩
  loopless := fun _ h => h.1 rfl

theorem meet_reachable {P : V → Prop} {pal : V → Finset C}
    (u v : {v // P v}) (h : ∃ c ∈ pal u.val, c ∈ pal v.val) :
    (meetGraph P pal).Reachable u v := by
  by_cases he : u = v
  · subst v; exact Reachable.rfl
  · exact Adj.reachable (G := meetGraph P pal) ⟨he,h⟩

/-- Collapse runs of unselected vertices along a walk. A singleton
palette outside P propagates its unique colour until the next selected
vertex. This applies also to walks in a vertex-deleted induced graph. -/
theorem project_walk (G : SimpleGraph V) (P : V → Prop) (pal : V → Finset C)
    (exterior : ∀ v, ¬ P v → ∃ c, pal v = {c})
    (intersect : ∀ {u v}, G.Adj u v → ∃ c ∈ pal u, c ∈ pal v)
    (a b : {v // P v}) (p : G.Walk a.val b.val) :
    (meetGraph P pal).Reachable a b := by
  classical
  let R := meetGraph P pal
  let State := fun x : V =>
    (∀ hx : P x, R.Reachable a ⟨x,hx⟩) ∧
    (¬ P x → ∀ c ∈ pal x, ∃ u : {v // P v}, R.Reachable a u ∧ c ∈ pal u.val)
  have init : State a.val :=
    ⟨fun _ => Reachable.rfl,fun hn => (hn a.property).elim⟩
  have step {u v : V} (h : G.Adj u v) (st : State u) : State v := by
    obtain ⟨c,hu,hv⟩ := intersect h
    constructor
    · intro hs
      by_cases hp : P u
      · exact (st.1 hp).trans (meet_reachable ⟨u,hp⟩ ⟨v,hs⟩ ⟨c,hu,hv⟩)
      · obtain ⟨w,hw,hc⟩ := st.2 hp c hu
        exact hw.trans (meet_reachable w ⟨v,hs⟩ ⟨c,hc,hv⟩)
    · intro hn z hz
      obtain ⟨z',hz'⟩ := exterior v hn
      have ez : z = c := by
        rw [hz'] at hv hz
        exact (mem_singleton.mp hz).trans (mem_singleton.mp hv).symm
      subst z
      by_cases hp : P u
      · exact ⟨⟨u,hp⟩,st.1 hp,hu⟩
      · exact st.2 hp c hu
  have transport {u v : V} (w : G.Walk u v) : State u → State v := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hh => ih (step h hh)
  exact (transport p init).1 b.property

theorem project_reachable (G : SimpleGraph V) (P : V → Prop) (pal : V → Finset C)
    (exterior : ∀ v, ¬ P v → ∃ c, pal v = {c})
    (intersect : ∀ {u v}, G.Adj u v → ∃ c ∈ pal u, c ∈ pal v)
    (a b : {v // P v}) (h : G.Reachable a.val b.val) :
    (meetGraph P pal).Reachable a b := by
  obtain ⟨p⟩ := h
  exact project_walk G P pal exterior intersect a b p

end TIR3.PalettePathProjection

#print axioms TIR3.PalettePathProjection.project_reachable
