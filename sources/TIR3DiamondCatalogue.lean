import TIR3DiamondCircuits

open scoped Classical BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge TIR2.M08.V88
open TIR3.DiamondGraph TIR3.DiamondParity TIR3.DiamondSignatures TIR3.DiamondCircuits
namespace TIR3.DiamondCatalogue
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {e : E} {u v : V} (L : Labelling G)
variable (uv : u ≠ v) (he : G.ends e = {u,v})
variable {q : E} (qe : q ≠ e)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

noncomputable abbrev L₂ := expandLabels e u v L uv he
noncomputable abbrev Catalog := LCols (openSig (L₂ L uv he) (opening q qe))

theorem circuit_map {P Q F : Type*} [DecidableEq P] [DecidableEq Q]
    (f : P ≃ Q) (A : Finset P) (sig : Q → F → ZMod 2)
    (h : _root_.M08.V85.Circuit (fun p r => sig (f p) r) A) :
    _root_.M08.V85.Circuit sig (A.map f.toEmbedding) := by
  refine ⟨h.1.map,fun r => by rw [Finset.sum_map]; exact h.2.1 r,?_⟩
  intro B hB hne hz
  let C := (f.finsetCongr).symm B
  have map_C : C.map f.toEmbedding = B := (f.finsetCongr).apply_symm_apply B
  have sub : C ⊆ A := Finset.map_subset_map.mp (map_C.symm ▸ hB)
  have ne : C.Nonempty := by rw [← Finset.map_nonempty (f := f.toEmbedding),map_C]; exact hne
  have z (r : F) : ∑ p ∈ C, sig (f p) r = 0 := by have m := hz r; rw [← map_C,Finset.sum_map] at m; exact m
  rw [← map_C,h.2.2 C sub ne z]

theorem physicalLift (c : LCols (openSig L q)) :
    _root_.M08.V85.Circuit (openSig (L₂ L uv he) (opening q qe))
      ((lift (activating (e := e) L u) c.val).map tag.toEmbedding) :=
  circuit_map tag _ _ (lifted_circuit L uv he qe c)

theorem trio_corr (a : Fin 4) :
    ((∅ : Finset (Old V)).disjSum (TIR3.DiamondParity.trio a)).map tag.toEmbedding =
      toPointSet (singleTrio (.inr a : VX V)) := by
  classical
  ext ⟨x,j⟩
  have eq (p : Old V ⊕ New) : tag.toEmbedding p = (x,j) ↔ p = tag.symm (x,j) := tag.eq_symm_apply.symm
  rw [Finset.mem_map]
  simp only [eq,exists_eq_right]
  cases x with
  | inl x =>
    change Sum.inl (x,j) ∈ _ ↔ _
    rw [mem_toPointSet]
    fin_cases j <;> simp [singleTrio,selected,zeroMask]
  | inr b =>
    change Sum.inr (b,j) ∈ _ ↔ _
    rw [mem_toPointSet]
    simp only [Finset.inr_mem_disjSum,TIR3.DiamondParity.mem_trio]
    by_cases es : b = a
    · subst b
      fin_cases j <;> simp [singleTrio,selected,cornerTrio]
    · fin_cases j <;> simp [singleTrio,selected,zeroMask,es]

theorem physicalTrio (a : Fin 4) :
    _root_.M08.V85.Circuit (openSig (L₂ L uv he) (opening q qe))
      (((∅ : Finset (Old V)).disjSum (TIR3.DiamondParity.trio a)).map tag.toEmbedding) := by
  rw [trio_corr]
  let A := toPointSet (singleTrio (.inr a : VX V))
  let N := L₂ L uv he
  have closed := (literalCircuit_iff_minimal N _).mpr (singleTrio_minimal N (.inr a))
  refine ⟨closed.1,fun r => closed.2.1 r.val,?_⟩
  intro B hB hne hz
  apply closed.2.2 B hB hne
  intro f
  by_cases h : f = opening q qe
  · subst f
    apply Finset.sum_eq_zero
    rintro ⟨v,i⟩ hp
    have m := hB hp
    rw [mem_toPointSet] at m
    have E : v = Sum.inr a := by
      by_contra h
      simp [singleTrio,h,selected] at m
      fin_cases i <;> contradiction
    subst v
    exact retained_new_zero L uv he (a,i) ⟨q,qe⟩
  · exact hz ⟨f,h⟩

noncomputable def index : LCols (openSig L q) ⊕ Fin 4 ↪ Catalog L uv he qe where
  toFun := Sum.elim
    (fun c => ⟨_,physicalLift L uv he qe c⟩)
    (fun a => ⟨_,physicalTrio L uv he qe a⟩)
  inj' := by
    classical
    intro x y h
    let A : LCols (openSig L q) ⊕ Fin 4 → Finset (Old V ⊕ New) :=
      Sum.elim (fun c => lift (activating (e := e) L u) c.val) (fun a => (∅ : Finset (Old V)).disjSum (TIR3.DiamondParity.trio a))
    have hh : (A x).map tag.toEmbedding = (A y).map tag.toEmbedding := by
      cases x <;> cases y <;> exact congrArg Subtype.val h
    have H := Finset.map_injective tag.toEmbedding hh
    cases x with
    | inl c =>
      cases y with
      | inl d =>
        exact congrArg Sum.inl (Subtype.ext (lift_injective _ H))
      | inr a =>
        change lift (activating (e := e) L u) c.val = (∅ : Finset _).disjSum _ at H
        have hh := congrArg Finset.toLeft H
        simp only [lift,Finset.toLeft_disjSum] at hh
        exact (Finset.not_nonempty_empty (hh ▸ c.property.1)).elim
    | inr a =>
      cases y with
      | inl c =>
        change (∅ : Finset _).disjSum _ = lift (activating (e := e) L u) c.val at H
        have hh := congrArg Finset.toLeft H
        simp only [lift,Finset.toLeft_disjSum] at hh
        exact (Finset.not_nonempty_empty (hh.symm ▸ c.property.1)).elim
      | inr b =>
        have hh := congrArg Finset.toRight H
        simp only [A,Sum.elim_inr,Finset.toRight_disjSum] at hh
        have g : (a,0) ∈ TIR3.DiamondParity.trio a := by simp
        rw [hh,TIR3.DiamondParity.mem_trio] at g
        exact congrArg Sum.inr g.1

end TIR3.DiamondCatalogue

#print axioms TIR3.DiamondCatalogue.physicalLift
#print axioms TIR3.DiamondCatalogue.physicalTrio
#print axioms TIR3.DiamondCatalogue.index
