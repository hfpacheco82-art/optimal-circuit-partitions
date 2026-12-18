import AM11V97Cycle
namespace TIR2.AM11.V97
open TIR2.V88.Separators
local notation "Reach" => Relation.ReflTransGen

/-- Order around the six-cycle: interface 0, interface 1, diamond port 1,
inner 1, inner 0, diamond port 0. Chords supply the two missing edges
of the diamond. In particular (3,4) can be opened. -/
def LeafAdj (u v : Fin 6) : Prop :=
  CycleAdj u v ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 5)

instance (u v : Fin 6) : Decidable (LeafAdj u v) :=
  inferInstanceAs (Decidable ((u+1=v ∨ v+1=u) ∨ _))

theorem leaf_symm : Symmetric LeafAdj := by
  intro u v h
  rcases h with h|h|h|h|h
  · exact .inl (cycleSymm h)
  · exact .inr (.inr (.inl h.symm))
  · exact .inr (.inl h.symm)
  · exact .inr (.inr (.inr (.inr h.symm)))
  · exact .inr (.inr (.inr (.inl h.symm)))

theorem leaf_irrefl : Irreflexive LeafAdj := (by decide : ∀ u : Fin 6, ¬ LeafAdj u u)

theorem leaf_survivor (d : Fin 6) : Conn LeafAdj (fun u => u ≠ d) := by
  intro u v hu hv
  have H := cycle_delete d u v hu hv
  clear hu hv
  induction H with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1,h.2.1,Or.inl h.2.2⟩

theorem leaf_connected : Conn LeafAdj (fun _ => True) := by
  intro u v _ _
  have H := cycle_conn u v trivial trivial
  induction H with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨trivial,trivial,Or.inl h.2.2⟩

def leafOther (b : Bool) : Fin 6 := if b then 2 else 5
def leafSeam (b : Bool) : Fin 6 := if b then 1 else 0

theorem leaf_seam_neighbors (b : Bool) (x : Fin 6) :
    LeafAdj (leafSeam b) x ↔ x = leafSeam (!b) ∨ x = leafOther b := by
  cases b <;> fin_cases x <;> decide

theorem leaf_other_not_seam : ∀ b c : Bool, leafOther b ≠ leafSeam c := by decide

theorem leaf_interior_degree : ∀ u : Fin 6, 2 ≤ u.val →
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ v, LeafAdj u v ↔ v=a ∨ v=b ∨ v=c := by
  decide

theorem leaf_opening : LeafAdj 3 4 := by decide

#print axioms leaf_survivor
#print axioms leaf_interior_degree
end TIR2.AM11.V97
