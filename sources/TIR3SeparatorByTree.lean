import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph

namespace TIR3.SeparatorByTree

variable {V A : Type*}

/-- Deleting a node of an acyclic graph separates any two distinct
neighbours. Use the bridge property so the graph does not need to be
finite or the avoiding walk to be simple. -/
theorem neighbours_disconnected (T : SimpleGraph A) (ht : T.IsAcyclic)
    {p a b : A} (ha : T.Adj p a) (hb : T.Adj p b) (hab : a ≠ b) :
    ¬ (T.induce {x | x ≠ p}).Reachable ⟨a,ha.ne.symm⟩ ⟨b,hb.ne.symm⟩ := by
  let D := T \ fromEdgeSet ({Sym2.mk (p,a)} : Set (Sym2 A))
  let sub : T.induce {x | x ≠ p} →g D := {
    toFun := Subtype.val
    map_rel' := by
      intro u v huv
      change (T \ fromEdgeSet {Sym2.mk (p,a)}).Adj u.val v.val
      rw [sdiff_adj]
      refine ⟨huv,?_⟩
      intro hh
      have h := Set.mem_singleton_iff.mp ((fromEdgeSet_adj _).mp hh).1
      rcases Sym2.mk_eq_mk_iff.mp h with h | h
      · exact u.property (congrArg Prod.fst h)
      · exact v.property (congrArg Prod.snd h) }
  have pb : D.Adj p b := by
    change (T \ fromEdgeSet {Sym2.mk (p,a)}).Adj p b
    rw [sdiff_adj]
    refine ⟨hb,?_⟩
    intro hh
    have h := Set.mem_singleton_iff.mp ((fromEdgeSet_adj _).mp hh).1
    rcases Sym2.mk_eq_mk_iff.mp h with h | h
    · exact hab (congrArg Prod.snd h).symm
    · exact ha.ne (congrArg Prod.fst h)
  intro hpath
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp ht ha
  have hp' : D.Reachable a b := by simpa [sub] using hpath.map sub
  exact (isBridge_iff.mp bridge).2 (pb.reachable.trans hp'.symm)

/-- A vertex map that sends each edge to a reachable pair sends every
walk to a reachable pair. In §8.4 the target is the incidence tree with
one node deleted; edge images can have zero, one or two steps. -/
theorem lift_reachable (F : SimpleGraph V) (T : SimpleGraph A) (φ : V → A)
    (step : ∀ {u v}, F.Adj u v → T.Reachable (φ u) (φ v))
    {u v : V} (h : F.Reachable u v) : T.Reachable (φ u) (φ v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.rfl
  | cons h _ ih => exact (step h).trans ih

/-- The path obstruction used to recognize a physical separating pair. -/
theorem forbidden_path (F : SimpleGraph V) (T : SimpleGraph A) (ht : T.IsAcyclic)
    {p a b : A} (ha : T.Adj p a) (hb : T.Adj p b) (hab : a ≠ b)
    (φ : V → {x // x ≠ p})
    (step : ∀ {u v}, F.Adj u v → (T.induce {x | x ≠ p}).Reachable (φ u) (φ v))
    {u v : V} (hu : (φ u).val = a) (hv : (φ v).val = b) : ¬ F.Reachable u v := by
  intro h
  apply neighbours_disconnected T ht ha hb hab
  have A : φ u = ⟨a,ha.ne.symm⟩ := Subtype.ext hu
  have B : φ v = ⟨b,hb.ne.symm⟩ := Subtype.ext hv
  simpa only [A,B] using lift_reachable F (T.induce {x | x ≠ p}) φ step h

end TIR3.SeparatorByTree

#print axioms TIR3.SeparatorByTree.neighbours_disconnected
#print axioms TIR3.SeparatorByTree.forbidden_path
