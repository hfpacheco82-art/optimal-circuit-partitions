import AM13SplitTree
import AM11V98PhysicalFinal
import M08V88BuildSelect
open Classical

open scoped BigOperators
open TIR2.V88.Separators TIR2.Amigo05.V70 TIR2.V57.Geometry TIR2.M08.V88

namespace TIR2.AM13.Tree
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)
variable (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
variable (ho : ∀ i, ¬ Ends (M := M) s t i)

def terminalRead (v : V) (j : Fin 3) (C : Finset (V × Fin 4)) : ℝ :=
  if (∑ p ∈ C, if p.1 = v ∧ p.2.val ≠ j.val then (1 : ZMod 2) else 0) = 1 then 1 else 0

theorem terminalRead_points (v : V) (j : Fin 3) (m : V → Mask) :
    terminalRead v j (points m) = if flagAt (m v) j = true then 1 else 0 := by
  classical
  unfold terminalRead
  have E :
      (∑ p ∈ points m, if p.1 = v ∧ p.2.val ≠ j.val then (1 : ZMod 2) else 0) =
        if flagAt (m v) j = true then 1 else 0 := by
    rw [points,Finset.sum_filter,Fintype.sum_prod_type]
    simp only [← ite_and]
    have F (u : V) (p : Fin 4) :
        (if hasPoint (m u) p = true ∧ (u = v ∧ p.val ≠ j.val) then (1 : ZMod 2) else 0) =
          if u = v then (if hasPoint (m u) p = true ∧ p.val ≠ j.val then 1 else 0) else 0 := by
      by_cases h : u = v <;> simp [h]
    simp_rw [F,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq']
    simpa using point_bit_parity (m v) j
  rw [E]
  cases flagAt (m v) j <;> simp

include sym irr cub bc hs ho in
/-- Each selection, in the same graph and at the same opening, consists
of n+1 literal minimal pieces and gives both terminal masses exactly one. -/
theorem split_literal_two_terminal (x y : Copy L)
    (hx : x.orig = s) (hy : y.orig = t) (hxy : x.bits = y.bits)
    (A : Finset I) (j k : Fin 3) (hj : N.nbr s j = t) (hk : N.nbr t k = s) :
      ∃ (col : SelectIndex M L A ↪ LCols (pointSig N (A := Enabled s t)))
        (z : LCols (pointSig N (A := Enabled s t)) → ℝ),
        (∀ c, (col c).val = (AM11.V98.fibres (chosenOwner M L N sym irr A) c)) ∧
        LiteralFeasible (pointSig N (A := Enabled s t)) z ∧
        (∑ c, z c) = (Fintype.card V : ℝ) + 1 ∧
        (∑ c, z c * terminalRead s j c.val) = 1 ∧
        (∑ c, z c * terminalRead t k c.val) = 1 ∧
        (∀ c, z c = (if c ∈ Finset.univ.map col then 1 else 0)) := by
  classical
  let C : SelectIndex M L A → LCols (pointSig N (A := Enabled s t)) := fun i =>
    ⟨points (allColumn N sym i),pointCircuit_of_open N
      (allColumn_minimal_after_open N sym irr cub bc hs (restricted_hopen M ho A) i)⟩
  let own := chosenOwner M L N sym irr A
  have owns (c : SelectIndex M L A) (p : V × Fin 4) :
      p ∈ (C c).val ↔ own p = c := by
    change p ∈ points (allColumn N sym c) ↔ _
    rw [← chosen_owner_fibre_masks M L N sym irr A c,AM11.V98.mem_fibres]
  let col : SelectIndex M L A ↪ LCols (pointSig N (A := Enabled s t)) :=
    ⟨C, by
      intro c d h
      obtain ⟨p,hp⟩ := (C c).property.1
      exact ((owns c p).mp hp).symm.trans ((owns d p).mp (h ▸ hp))⟩
  obtain ⟨z,hfeas,hobj,hz⟩ := witness_partition (pointSig N (A := Enabled s t)) own col owns
  have sum_indicator (f : LCols (pointSig N (A := Enabled s t)) → ℝ) :
      (∑ c, z c * f c) = ∑ c : SelectIndex M L A, f (col c) := by
    simp only [hz,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun c => c ∈ Finset.univ.map col) = Finset.univ.map col by
      ext q
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)]
    exact Finset.sum_map _ _ _
  have Mcard := num_columns_after_open (L := restricted M L A) sym irr cub bc hs (restricted_hopen M ho A)
  have both (v : V) (i : Fin 3) (hr : ∀ c : SelectIndex M L A, flagAt (allColumn N sym c v) i = true ↔ c = cell M L A x) :
      (∑ c, z c * terminalRead v i c.val) = 1 := by
    rw [sum_indicator]
    change (∑ c : SelectIndex M L A, terminalRead v i (points (allColumn N sym c))) = 1
    simp_rw [terminalRead_points,hr]
    simp
  have r₁ := lift_identifies_passage M L N sym irr ho A x y hx hy hxy j hj
  have r₂ := lift_identifies_passage M L N sym irr (s:=t) (t:=s)
    (fun i h => ho i (h.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)))
    A y x hy hx hxy.symm k hk
  have hyx : cell M L A y = cell M L A x := by
    apply congrArg Sum.inl
    apply Subtype.ext
    apply funext
    intro i
    exact congrFun hxy.symm i.val
  rw [hyx] at r₂
  exact ⟨col,z,fun c => (chosen_owner_fibre_masks M L N sym irr A c).symm,
    hfeas,by rw [hobj,Mcard]; push_cast; rfl,both s j r₁,both t k r₂,hz⟩

/-- The selected construction at the empty set is exactly the canonical
partition: the closed pieces are every vertex trio, and the distinguished
passage is their complement (the full star set). -/
theorem empty_is_canonical (x : Copy L) :
    (physicalPartition M L N sym irr cub bc hs ho x ∅).closed =
      Finset.univ.image (fun v : V => points (TMask v)) := by
  classical
  ext C
  simp only [physicalPartition, AM11.V98.fromOwners, Finset.mem_map, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a,ha,hf⟩
    have han := ha
    have hf' : AM11.V98.fibres (chosenOwner M L N sym irr ∅) a = C := hf
    rw [chosen_owner_fibre_masks] at hf'
    rcases a with b | ⟨i|v⟩
    · exfalso
      apply han
      apply congrArg Sum.inl
      apply Subtype.ext
      funext i
      exact False.elim (Finset.not_mem_empty _ i.property)
    · exact False.elim (Finset.not_mem_empty _ i.property)
    · exact ⟨v.val,hf'⟩
  · rintro ⟨v,rfl⟩
    let a : SelectIndex M L ∅ := .inr (.inr ⟨v,fun i => (Finset.not_mem_empty _ i.property).elim⟩)
    refine ⟨a,?_,?_⟩
    · exact Sum.inr_ne_inl
    · change AM11.V98.fibres (chosenOwner M L N sym irr ∅) a = _
      rw [chosen_owner_fibre_masks]
      rfl

#print axioms empty_is_canonical
#print axioms terminalRead_points
#print axioms split_literal_two_terminal
end
end TIR2.AM13.Tree
