import TIR3SeparatorByTree
import TIR3PaletteIncidenceGraph

open Finset SimpleGraph TIR3.PaletteIncidenceGraph
open TIR3.SeparatorByTree
namespace TIR3.MixedTreeProjection

variable {V I C : Type*} [DecidableEq C]

def φ (P : V → Prop) [DecidablePred P]
    (comp : {v // P v} → I) (extColour : {v // ¬ P v} → C) (v : V) : I ⊕ C :=
  if h : P v then .inl (comp ⟨v,h⟩) else .inr (extColour ⟨v,h⟩)

theorem never_deleted (P : V → Prop) [DecidablePred P]
    (comp : {v // P v} → I) (extColour : {v // ¬ P v} → C) (bad : I)
    (avoids : ∀ v, comp v ≠ bad) (v : V) :
    φ P comp extColour v ≠ .inl bad := by
  by_cases hv : P v
  · simpa [φ,hv] using avoids ⟨v,hv⟩
  · simp [φ,hv]

def φ' (P : V → Prop) [DecidablePred P]
    (comp : {v // P v} → I) (extColour : {v // ¬ P v} → C) (bad : I)
    (avoids : ∀ v, comp v ≠ bad) (v : V) :
    {x : I ⊕ C // x ≠ .inl bad} :=
  ⟨φ P comp extColour v,never_deleted P comp extColour bad avoids v⟩

theorem reach_to_colour (P : V → Prop) [DecidablePred P]
    (comp : {v // P v} → I) (extColour : {v // ¬ P v} → C) (bad : I)
    (avoids : ∀ v, comp v ≠ bad) (row : I → Finset C) (pal : V → Finset C)
    (inc : ∀ v : {v // P v}, pal v.val ⊆ row (comp v))
    (ext : ∀ v : {v // ¬ P v}, pal v.val = {extColour v})
    (v : V) {c : C} (h : c ∈ pal v) :
    ((incidence row).induce {x | x ≠ Sum.inl bad}).Reachable
      (φ' P comp extColour bad avoids v) ⟨.inr c,by simp⟩ := by
  by_cases hv : P v
  · apply Adj.reachable
    change (incidence row).Adj (φ P comp extColour v) (.inr c)
    rw [show φ P comp extColour v = .inl (comp ⟨v,hv⟩) by simp [φ,hv]]
    exact inc ⟨v,hv⟩ h
  · have hh : c = extColour ⟨v,hv⟩ := mem_singleton.mp (ext ⟨v,hv⟩ ▸ h)
    have he : φ' P comp extColour bad avoids v =
        (⟨.inr c,by simp⟩ : {x : I ⊕ C // x ≠ .inl bad}) := by
      exact Subtype.ext (by simp [φ',φ,hv,hh])
    rw [he]

/-- If all allowed physical edges have a common colour, their walks lift
to the incidence graph with the designated pair node deleted. Their
endpoints cannot see two different colours of that node in a tree. -/
theorem ends_cannot_join (G : SimpleGraph V) (P : V → Prop) [DecidablePred P]
    (comp : {v // P v} → I) (extColour : {v // ¬ P v} → C)
    (row : I → Finset C) (pal : V → Finset C) (bad : I)
    (avoids : ∀ v, comp v ≠ bad)
    (inc : ∀ v : {v // P v}, pal v.val ⊆ row (comp v))
    (ext : ∀ v : {v // ¬ P v}, pal v.val = {extColour v})
    (overlap : ∀ {u v}, G.Adj u v → ∃ c ∈ pal u, c ∈ pal v)
    (ht : (incidence row).IsAcyclic)
    {u v : V} {c₁ c₂ : C} (ha : c₁ ∈ row bad) (hb : c₂ ∈ row bad)
    (hne : c₁ ≠ c₂) (hu : c₁ ∈ pal u) (hv : c₂ ∈ pal v) : ¬ G.Reachable u v := by
  intro h
  let T := (incidence row).induce {x | x ≠ Sum.inl bad}
  let toColour := reach_to_colour P comp extColour bad avoids row pal inc ext
  have hp := lift_reachable G T (φ' P comp extColour bad avoids) (by
    intro x y he
    obtain ⟨c,hx,hy⟩ := overlap he
    exact (toColour x hx).trans (toColour y hy).symm) h
  have hab : Sum.inr c₁ ≠ (Sum.inr c₂ : I ⊕ C) := fun h => hne (Sum.inr.inj h)
  exact (neighbours_disconnected (incidence row) ht (p := .inl bad) (a := .inr c₁) (b := .inr c₂) ha hb hab)
    ((toColour u hu).symm.trans (hp.trans (toColour v hv)))

end TIR3.MixedTreeProjection

#print axioms TIR3.MixedTreeProjection.reach_to_colour
#print axioms TIR3.MixedTreeProjection.ends_cannot_join
