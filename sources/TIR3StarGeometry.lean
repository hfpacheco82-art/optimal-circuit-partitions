import TIR3TreeRegionGeometry

open scoped Classical
open TIR2.V88.Separators TIR3.TreeRegionGeometry

namespace TIR3.StarGeometry
variable {X : Type*} [Fintype X]
set_option linter.unusedSectionVars false

def star : SimpleGraph (Option X) where
  Adj a b := (a = none ∧ b ≠ none) ∨ (b = none ∧ a ≠ none)
  symm := by intro a b; tauto
  loopless := by intro a; tauto

noncomputable def withCentre (A : Finset X) : Region (star (X := X)) :=
  ⟨insert none (A.map ⟨some,Option.some_injective X⟩),
   ⟨none,by simp⟩, by
    intro a b ha hb
    let P (v : Option X) := v ∈ insert none (A.map ⟨some,Option.some_injective X⟩)
    have hn : P none := by simp [P]
    have left (a : Option X) (h : P a) : Relation.ReflTransGen (Link star.Adj P) a none := by
      cases a with
      | none => exact .refl
      | some a => exact .single ⟨h,hn,.inr ⟨rfl,by simp⟩⟩
    exact (left a ha).trans (reach_symm star.Adj star.symm (left b hb))⟩

noncomputable def optLeaves (R : Region (star (X := X))) : Finset X :=
  Finset.univ.filter (fun x => some x ∈ R.val)

theorem noCentre_single (R : Region (star (X := X))) (hn : none ∉ R.val) :
    ∃ x : X, R = singleton star (some x) := by
  obtain ⟨a,ha⟩ := R.property.1
  cases a with
  | none => exact (hn ha).elim
  | some a =>
    refine ⟨a,Subtype.ext (Finset.ext (fun b => ?_))⟩
    change b ∈ R.val ↔ b ∈ ({some a} : Finset (Option X))
    rw [Finset.mem_singleton]
    refine ⟨fun hb => ?_, fun h => h.symm ▸ ha⟩
    have H := R.property.2 (some a) b ha hb
    exact (reach_closed star.Adj H rfl (fun u v huv _ =>
      (huv.2.2.elim (fun h => hn (h.1 ▸ huv.1)) (fun h => hn (h.1 ▸ huv.2.1))).elim)).symm

noncomputable def encode (a : Finset X ⊕ X) : Region (star (X := X)) :=
  a.elim withCentre (fun x => singleton star (some x))

theorem encode_injective : Function.Injective (encode (X := X)) := by
  intro a b h
  have E := congrArg Subtype.val h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      congr 1
      ext x
      have hh := Finset.ext_iff.mp E (some x)
      simpa [encode,withCentre] using hh
    | inr b =>
      have hh := Finset.ext_iff.mp E (none : Option X)
      simp [encode,withCentre,TIR3.TreeRegionGeometry.singleton] at hh
  | inr a =>
    cases b with
    | inl b =>
      have hh := Finset.ext_iff.mp E (none : Option X)
      simp [encode,withCentre,TIR3.TreeRegionGeometry.singleton] at hh
    | inr b =>
      simpa [encode,TIR3.TreeRegionGeometry.singleton] using E

theorem encode_surjective : Function.Surjective (encode (X := X)) := by
  intro R
  by_cases hn : none ∈ R.val
  · refine ⟨.inl (optLeaves R),Subtype.ext (Finset.ext (fun v => ?_))⟩
    cases v <;> simp [encode,withCentre,optLeaves,hn]
  · obtain ⟨x,hx⟩ := noCentre_single R hn
    exact ⟨.inr x,hx.symm⟩

theorem region_card :
    Fintype.card (Region (star (X := X))) = 2 ^ Fintype.card X + Fintype.card X := by
  rw [← Fintype.card_congr (Equiv.ofBijective encode ⟨encode_injective,encode_surjective⟩)]
  simp

theorem star_dimension :
    Module.finrank ℝ (vectorSpan ℝ (Q (star (X := X)))) = 2 ^ Fintype.card X - 1 := by
  rw [region_dimension,region_card,Fintype.card_option]
  omega

end TIR3.StarGeometry

#print axioms TIR3.StarGeometry.star_dimension
