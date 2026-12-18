import CP07V99Compression

open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (S : Finset V)

abbrev PhysicalOcc (S : Finset V) := {p : V × Fin 4 // p.1 ∈ S ∨ p.2 = 3}
abbrev CompressedOcc (G : Network V E) (S : Finset V) :=
  ({v : V // v ∈ S} × Fin 4) ⊕ Components G S

def occMap (p : PhysicalOcc S) : CompressedOcc G S :=
  if hv : p.val.1 ∈ S then .inl (⟨p.val.1,hv⟩,p.val.2)
  else .inr (Quot.mk _ ⟨p.val.1,hv⟩)

theorem occMap_surjective : Function.Surjective (occMap (G := G) S) := by
  rintro (⟨v,i⟩|c)
  · exact ⟨⟨(v.val,i),Or.inl v.property⟩,by simp [occMap,v.property]⟩
  · obtain ⟨v,rfl⟩ := Quot.mk_surjective c
    exact ⟨⟨(v.val,3),Or.inr rfl⟩,by simp [occMap,v.property]⟩

def dataBit (d : CompressedData (G := G) S) : CompressedOcc G S → Bool
  | .inl (v,i) => selected (d.1 v) i
  | .inr c => d.2 c

theorem mem_occMap (d : CompressedData (G := G) S) (p : PhysicalOcc S) :
    p.val ∈ toPointSet (reconstruct S d) ↔ dataBit S d (occMap S p) = true := by
  obtain ⟨⟨v,i⟩,h⟩ := p
  by_cases hv : v ∈ S
  · simp [occMap,reconstruct,hv,dataBit,mem_toPointSet]
  · have hi : i = 3 := h.resolve_left hv
    subst i
    simp [occMap,reconstruct,hv,dataBit,mem_toPointSet,starMask,selected]

theorem relation_subset_image (d e : CompressedData (G := G) S) :
    toPointSet (reconstruct S d) ⊆ toPointSet (reconstruct S e) ↔ dataLE S d e :=
  (pointSet_subset _ _).trans (reconstruct_order S d e)

/-- Compression preserves covering AND disjointness. No two different
components are identified; all repetitions inside a component carry one
common incidence bit. -/
theorem partition_iff {I : Type*} (d : I → CompressedData (G := G) S) :
    (∀ p : PhysicalOcc S, ∃! j, p.val ∈ toPointSet (reconstruct S (d j))) ↔
      (∀ q : CompressedOcc G S, ∃! j, dataBit S (d j) q = true) := by
  constructor
  · intro h q
    obtain ⟨p,rfl⟩ := occMap_surjective S q
    simpa only [mem_occMap] using h p
  · intro h p
    simpa only [mem_occMap] using h (occMap S p)

/-- Adding back a removed row preserves minimality of a dependency provided
the full row vanishes on the selected set. -/
theorem restore_row_minimal {α β : Type*} [DecidableEq α] (f : α → β → ZMod 2)
    (Q : β → Prop) (C : Finset α)
    (hn : C.Nonempty) (hf : ∀ b, ∑ x ∈ C, f x b = 0)
    (hm : ∀ D ⊆ C, D.Nonempty → (∀ b, Q b → ∑ x ∈ D, f x b = 0) → D = C) :
    C.Nonempty ∧ (∀ b, ∑ x ∈ C, f x b = 0) ∧
      ∀ D ⊆ C, D.Nonempty → (∀ b, ∑ x ∈ D, f x b = 0) → D = C :=
  ⟨hn,hf,fun D hsub hne hzero => hm D hsub hne (fun b _ => hzero b)⟩

end TIR2.CP07.V99
