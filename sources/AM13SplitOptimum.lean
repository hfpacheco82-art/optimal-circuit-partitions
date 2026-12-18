import AM13SplitBridge
import AM13Geometry
import AM13Tree
import AM11V97StandardSelector

open TIR2.V57.Geometry TIR2.V88.Separators TIR2.V80 TIR2.M08.V88 TIR2.CP07.V99.AM11
open TIR2.V87.AM13 TIR2.Amigo05.V70 TIR2.AM11.V97 TIR2.V87.NetworkOpening
open scoped BigOperators symmDiff
open Classical

namespace TIR2.AM13.Tree
noncomputable section
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] {G : Network V E}
variable (N : Numbering (adj := Adjacent G))

theorem netIrr : Irreflexive (Adjacent G) := fun _ h => h.1 rfl

theorem netSym : Symmetric (Adjacent G) := fun _ _ h => adjacent_symm G h

theorem cubic_numbering (N : Numbering (adj := Adjacent G)) : Cubic (Adjacent G) := by
  intro u
  refine ⟨N.nbr u 0,N.nbr u 1,N.nbr u 2,
    fun h => (by decide : (0 : Fin 3) ≠ 1) (N.inject u h),
    fun h => (by decide : (0 : Fin 3) ≠ 2) (N.inject u h),
    fun h => (by decide : (1 : Fin 3) ≠ 2) (N.inject u h),?_⟩
  intro v
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (N.adjNbr _ _).mp h
    fin_cases i
    · exact .inl hi.symm
    · exact .inr (.inl hi.symm)
    · exact .inr (.inr hi.symm)
  · rintro (rfl|rfl|rfl) <;> apply adjPort

include N in
/-- An arbitrary finite set of actual separator edges (chosen without
duplicates) supplies a SplitSpec; the matching assumption is a proved
consequence of the simple, cubic biconnected graph. -/
theorem splitSpec_of_edges (bc : Biconn (Adjacent G)) (e : I ↪ E)
    (sep : ∀ i, ∃ u v, G.ends (e i) = {u,v} ∧ SplitEdge (Adjacent G) u v) :
    ∃ M : SplitSpec (I:=I) (Adjacent G), ∀ i, G.ends (e i) = {M.left i, M.right i} := by
  choose u v he hs using sep
  have inj (i j : I) (h : (u i = u j ∧ v i = v j) ∨ (u i = v j ∧ v i = u j)) : i = j := by
    apply e.injective
    apply G.simple
    rw [he,he]
    rcases h with ⟨p,q⟩|⟨p,q⟩
    · simp [p,q]
    · simpa [p,q] using (Finset.pair_comm (v j) (u j))
  exact ⟨splitSpecOfSet (netSym (G:=G)) (netIrr (G:=G)) (cubic_numbering N) bc u v hs inj,he⟩

theorem splitLiteral_optimum (M : SplitSpec (I:=I) (Adjacent G)) (L : SideLabels M)
    {s t : V} {q : E} (hst : s ≠ t) (he : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (ho : ∀ i, ¬ Ends (M:=M) s t i) (x y : Copy L)
    (hx : x.orig = s) (hy : y.orig = t) (hxy : x.bits = y.bits) (A : Finset I) :
    ∃ (col : SelectIndex M L A ↪ LCols (openSig (numberedLabelling N) q))
      (z : LCols (openSig (numberedLabelling N) q) → ℝ),
      (∀ i, (col i).val = (AM11.V98.fibres
        (chosenOwner M L N (netSym (G:=G)) (netIrr (G:=G)) A) i)) ∧
      LiteralFeasible (openSig (numberedLabelling N) q) z ∧
      (∑ c, z c) = (Fintype.card V : ℝ) + 1 ∧
      terminalMass (numberedLabelling N) q s z = 1 ∧
      terminalMass (numberedLabelling N) q t z = 1 ∧
      (∀ c, z c = (if c ∈ Finset.univ.map col then 1 else 0)) ∧
      (∀ f, LiteralFeasible (openSig (numberedLabelling N) q) f →
        terminalMass (numberedLabelling N) q s f = 1 →
        terminalMass (numberedLabelling N) q t f = 1 → (∑ c, f c) ≤ (∑ c, z c)) := by
  let sym := netSym (G:=G)
  let irr := netIrr (G:=G)
  let cub := cubic_numbering N
  have hs : Adjacent G s t := ⟨hst,q,he⟩
  let C (i : SelectIndex M L A) : LCols (openSig (numberedLabelling N) q) :=
    ⟨points (allColumn N sym i),(pointCircuit_equiv N he _).mpr
      (pointCircuit_of_open N (allColumn_minimal_after_open N sym irr cub bc hs
        (restricted_hopen M ho A) i))⟩
  let own := chosenOwner M L N sym irr A
  have H (i : SelectIndex M L A) (p : V × Fin 4) : p ∈ (C i).val ↔ own p = i := by
    change p ∈ points (allColumn N sym i) ↔ _
    rw [← chosen_owner_fibre_masks M L N sym irr A i,AM11.V98.mem_fibres]
  let col : SelectIndex M L A ↪ LCols (openSig (numberedLabelling N) q) :=
    ⟨C,fun i j h => by
      obtain ⟨p,hp⟩ := (C i).property.1
      exact ((H i p).mp hp).symm.trans ((H j p).mp (h ▸ hp))⟩
  obtain ⟨z,hfeas,hobj,hz⟩ := witness_partition (openSig (numberedLabelling N) q) own col H
  have sm (f : LCols (openSig (numberedLabelling N) q) → ℝ) :
      (∑ c, z c * f c) = ∑ a : SelectIndex M L A, f (col a) := by
    simp_rw [hz,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun c => c ∈ Finset.univ.map col) = Finset.univ.map col by
      ext d; simp only [Finset.mem_filter,Finset.mem_univ,true_and]]
    exact Finset.sum_map _ _ _
  have half (a b : V) (hab : G.ends q = {a,b}) (i : Fin 3) (hi : N.nbr a i = b)
      (hf : ∀ c : SelectIndex M L A, flagAt (allColumn N sym c a) i = true ↔ c = cell M L A x) :
      terminalMass (numberedLabelling N) q a z = 1 := by
    unfold terminalMass
    rw [sm]
    simp_rw [half_eq_port N hab i hi]
    change (∑ c : SelectIndex M L A, terminalRead a i (points (allColumn N sym c))) = 1
    simp_rw [terminalRead_points,hf]
    simp
  obtain ⟨j,hj⟩ := (N.adjNbr _ _).mp hs
  obtain ⟨k,hk⟩ := (N.adjNbr _ _).mp (sym hs)
  have f₁ := lift_identifies_passage M L N sym irr ho A x y hx hy hxy j hj
  have f₂ := lift_identifies_passage M L N sym irr (s:=t) (t:=s)
    (fun i h => ho i (h.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)))
    A y x hy hx hxy.symm k hk
  rw [cell_eq_of M L A (fun i _ => congrFun hxy.symm i)] at f₂
  have hnum := num_columns_after_open (L := restricted M L A) sym irr cub bc hs (restricted_hopen M ho A)
  have obj2 : (∑ c, z c) = (Fintype.card V : ℝ) + 1 := by rw [hobj,hnum]; push_cast; rfl
  refine ⟨col,z,fun a => (chosen_owner_fibre_masks M L N sym irr A a).symm,hfeas,obj2,
    half s t he j hj f₁,half t s (he.trans (Finset.pair_comm _ _)) k hk f₂,hz,?_⟩
  intro f hf H J
  rw [obj2]
  exact (arbitrary_labelling_optimum _ q hst he bc).1 f hf H J

#print axioms splitSpec_of_edges
#print axioms splitLiteral_optimum
end
end TIR2.AM13.Tree
