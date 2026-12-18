import AM11V99Open

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V96

namespace TIR2.CP07.V99.AM11
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

abbrev Pt (V : Type*) := V × Fin 4

def canonOwn (p : Pt V) : Option V := TIR2.Amigo05.V70.owner p
def canonMask (a : Option V) : V → Mask := partitionCols a

theorem canon_spec (a : Option V) (p : Pt V) :
    p ∈ toPointSet (canonMask a) ↔ canonOwn p = a := by
  obtain ⟨v,j⟩ := p
  exact (mem_toPointSet _ v j).trans (partition_owns (v,j) a)

variable (r : Pt V → I)

abbrev ovL : Pt V → Option V ⊕ I := Sum.inl ∘ canonOwn
abbrev ovR : Pt V → Option V ⊕ I := Sum.inr ∘ r

noncomputable def lc (a : Option V) : TIR2.CP07.V96.Components (ovL (V:=V) (I:=I)) (ovR r) :=
  component _ _ (.inl a)
noncomputable def rc (b : I) : TIR2.CP07.V96.Components (ovL (V:=V) (I:=I)) (ovR r) :=
  component _ _ (.inr b)

noncomputable def marked : Finset V := by
  classical
  exact Finset.univ.filter (fun v => lc r (.some v) = lc r .none)

theorem mem_marked (v : V) :
    v ∈ marked r ↔ lc r (.some v) = lc r .none := by
  classical
  simp [marked]

theorem aligned (p : Pt V) : lc r (canonOwn p) = rc r (r p) :=
  component_edge _ _ p

/-- A shared literal piece has no edges to any other owner and cannot lie
in the component of a different canonical piece. -/
theorem shared_isolated (a : Option V) (b : I)
    (h : ∀ p : Pt V, canonOwn p = a ↔ r p = b) (x : Option V)
    (hx : x ≠ a) : rc r b ≠ lc r x := by
  classical
  let f : Option V ⊕ I → Bool := Sum.elim (fun a' => decide (a'=a)) (fun b' => decide (b'=b))
  let F : TIR2.CP07.V96.Components (ovL (V:=V) (I:=I)) (ovR r) → Bool :=
    Quotient.lift f (by
      intro u v huv
      change Relation.EqvGen (Step (ovL (V:=V) (I:=I)) (ovR r)) u v at huv
      induction huv with
      | rel _ _ hh =>
        obtain ⟨p,rfl,rfl⟩ := hh
        exact Bool.eq_iff_iff.mpr (by simpa [f,ovL,ovR] using h p)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2)
  intro hEq
  have H := congrArg F hEq
  change decide (b=b) = decide (x=a) at H
  simp [hx] at H

noncomputable def keepL (a : Option V) : Bool := @decide (lc r a = lc r .none) (Classical.propDecidable _)
noncomputable def keepR (i : I) : Bool := @decide (rc r i = lc r .none) (Classical.propDecidable _)

theorem keepL_true (a : Option V) : keepL r a = true ↔ lc r a = lc r .none := by
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

theorem keepR_true (i : I) : keepR r i = true ↔ rc r i = lc r .none := by
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

theorem keep_aligned (p : Pt V) : keepL r (canonOwn p) = keepR r (r p) := by
  rw [Bool.eq_iff_iff,keepL_true,keepR_true,aligned r p]

theorem canonical_selected_card :
    Fintype.card {a : Option V // keepL r a = true} = (marked r).card + 1 := by
  classical
  let f : {v : V // v ∈ marked r} ⊕ Unit → {a : Option V // keepL r a = true}
    | .inl v => ⟨.some v.val,(keepL_true r _).mpr ((mem_marked r v.val).mp v.property)⟩
    | .inr _ => ⟨.none,(keepL_true r _).mpr rfl⟩
  have hi : Function.Injective f := by
    rintro (a|a) (b|b) H
    · have h := Option.some.inj (congrArg Subtype.val H)
      exact congrArg Sum.inl (Subtype.ext h)
    · exact (Option.noConfusion (congrArg Subtype.val H))
    · exact (Option.noConfusion (congrArg Subtype.val H))
    · cases a; cases b; rfl
  have hs : Function.Surjective f := by
    rintro ⟨(_|v), hv⟩
    · exact ⟨.inr (),rfl⟩
    · exact ⟨.inl ⟨v,(mem_marked r v).mpr ((keepL_true r _).mp hv)⟩,rfl⟩
  simpa only [Fintype.card_sum,Fintype.card_unit,Fintype.card_coe] using
    (Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

variable (m : I → V → Mask)
variable (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
include own

omit own in
theorem picked_iff (p : Pt V) :
    keepR r (r p) = true ↔ p.1 ∈ marked r ∨ p.2 = 3 := by
  rw [← keep_aligned r p,keepL_true]
  by_cases h : p.2 = 3
  · simp [canonOwn,TIR2.Amigo05.V70.owner,h]
  · simp [canonOwn,TIR2.Amigo05.V70.owner,h,mem_marked]

theorem picked_onlyStars (b : {i : I // keepR r i = true}) :
    OnlyStars (marked r) (m b.val) := by
  intro v hv
  have h (j : Fin 3) : selected (m b.val v) j.castSucc = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hr := (own b.val (v,j.castSucc)).mp ((mem_toPointSet _ _ _).mpr ht)
    have ht' := (picked_iff r (v,j.castSucc)).mp (hr.symm ▸ b.property)
    exact ht'.elim hv (fun hs => by
      have hh := congrArg Fin.val hs
      change j.val = 3 at hh
      omega)
  exact Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) rfl))

theorem picked_noTrio (b : {i : I // keepR r i = true}) (v : V) :
    m b.val ≠ singleTrio v := by
  intro hh
  have share (p : Pt V) : canonOwn p = .some v ↔ r p = b.val := by
    rw [← canon_spec,← own,hh]
    rfl
  exact shared_isolated r (.some v) b.val share .none (by simp) ((keepR_true r _).mp b.property)

theorem picked_cover (p : PhysicalOcc (marked r)) :
    ∃! j : {i : I // keepR r i = true}, p.val ∈ toPointSet (m j.val) := by
  have hp := (picked_iff r p.val).mpr p.property
  refine ⟨⟨r p.val,hp⟩,(own _ _).mpr rfl,?_⟩
  intro j hj
  exact Subtype.ext ((own _ _).mp hj).symm

#print axioms picked_onlyStars
#print axioms picked_noTrio
#print axioms picked_cover
end TIR2.CP07.V99.AM11
