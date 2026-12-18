import TIR3PaletteIncidenceGraph

namespace TIR3.PaletteNoSingleton
open Finset SimpleGraph TIR3.PaletteIncidenceGraph
variable {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
  [DecidableEq V] [DecidableEq I] [DecidableEq C]

/-- A component represented by only one vertex cannot connect two colours
that also occur outside it, when the palette-intersection graph stays
connected without that vertex and the incidence graph is acyclic. -/
theorem singleton_impossible (H : SimpleGraph V) (comp : V → I)
    (pal : V → Finset C) (row : I → Finset C) (v : V)
    (hc : (H.induce {w | w ≠ v}).Connected)
    (ht : (incidence row).IsAcyclic)
    (includes : ∀ w, pal w ⊆ row (comp w))
    (overlap : ∀ {u w}, H.Adj u w → ∃ c ∈ pal u, c ∈ pal w)
    (single : ∀ w, comp w = comp v → w = v)
    {c₁ c₂ : C} (hne : c₁ ≠ c₂) (hv₁ : c₁ ∈ row (comp v)) (hv₂ : c₂ ∈ row (comp v))
    {x y : V} (hx : x ≠ v) (hy : y ≠ v) (hx₁ : c₁ ∈ pal x) (hy₂ : c₂ ∈ pal y) :
    False := by
  classical
  let row' := fun i => if i = comp v then (row i).erase c₁ else row i
  have bridge := (isAcyclic_iff_forall_adj_isBridge.mp ht)
    (show (incidence row).Adj (.inl (comp v)) (.inr c₁) from hv₁)
  let target := incidence row \ fromEdgeSet {Sym2.mk (Sum.inl (comp v), Sum.inr c₁)}
  have sub : incidence row' ≤ target := by
    have one {i : I} {c : C} (h : c ∈ row' i) : target.Adj (.inl i) (.inr c) := by
      change ((incidence row) \ _).Adj (.inl i) (.inr c)
      rw [sdiff_adj, fromEdgeSet_adj]
      have hkeep : c ∈ row i ∧ ¬(i = comp v ∧ c = c₁) := by
        by_cases hi : i = comp v <;> simp [row',hi] at h ⊢
        · exact ⟨h.2,h.1⟩
        · exact h
      refine ⟨hkeep.1,fun ⟨hbad,_⟩ => hkeep.2 ?_⟩
      rcases Sym2.mk_eq_mk_iff.mp (Set.mem_singleton_iff.mp hbad) with e | e
      · exact ⟨Sum.inl.inj (congrArg Prod.fst e), Sum.inr.inj (congrArg Prod.snd e)⟩
      · cases congrArg Prod.fst e
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact False.elim hab
      | inr c => exact one hab
    | inr c =>
      cases b with
      | inl i => exact (one hab).symm
      | inr c' => exact False.elim hab
  have address (w : {w | w ≠ v}) : comp w.val ≠ comp v := fun h => w.property (single _ h)
  let x' : {w | w ≠ v} := ⟨x,hx⟩
  let y' : {w | w ≠ v} := ⟨y,hy⟩
  have inc' (w : {w | w ≠ v}) : pal w.val ⊆ row' (comp w.val) := by
    simpa [row',address w] using includes w.val
  obtain ⟨p⟩ := hc x' y'
  have path := lift_palette_path (H.induce {w | w ≠ v}) (comp ∘ Subtype.val)
    (pal ∘ Subtype.val) row' inc' (fun h => overlap h) p
  have A : (incidence row').Adj (.inr c₁) (.inl (comp x)) := inc' x' hx₁
  have B : (incidence row').Adj (.inl (comp y)) (.inr c₂) := inc' y' hy₂
  have D : (incidence row').Adj (.inr c₂) (.inl (comp v)) := by
    change c₂ ∈ row' (comp v)
    simp [row',Ne.symm hne,hv₂]
  exact (isBridge_iff.mp bridge).2 (((A.reachable.trans (path.trans
    (B.reachable.trans D.reachable))).symm).mono sub)

end TIR3.PaletteNoSingleton

#print axioms TIR3.PaletteNoSingleton.singleton_impossible
