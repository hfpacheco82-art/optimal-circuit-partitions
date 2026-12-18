import AM13SplitOptimum

open TIR2.V57.Geometry TIR2.V88.Separators TIR2.V80 TIR2.M08.V88 TIR2.CP07.V99.AM11
open TIR2.V87.AM13 TIR2.Amigo05.V70 TIR2.AM11.V97 TIR2.V87.NetworkOpening
open scoped BigOperators symmDiff
open Classical

namespace TIR2.AM13.Tree
noncomputable section
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] {G : Network V E}

def IsOpenOptimum (L : Labelling G) (q : E) (s t : V) (P : CP07V98.Partition (V × Fin 4)) : Prop :=
  ∃ (z : LCols (openSig L q) → ℝ),
    LiteralFeasible (openSig L q) z ∧
    (∑ c, z c) = (Fintype.card V : ℝ) + 1 ∧
    terminalMass L q s z = 1 ∧ terminalMass L q t z = 1 ∧
    (∀ c, z c = if c.val = P.passage ∨ c.val ∈ P.closed then 1 else 0) ∧
    (∀ y, LiteralFeasible (openSig L q) y →
      terminalMass L q s y = 1 → terminalMass L q t y = 1 → (∑ c, y c) ≤ (∑ c, z c))

/-- The actual observation partition is exactly the eligible literal LP
optimizer: not just another feasible point with the same objective. -/
theorem physicalPartition_optimum (N : Numbering (adj := Adjacent G))
    (M : SplitSpec (I:=I) (Adjacent G)) (L : SideLabels M)
    {s t : V} {q : E} (hst : s ≠ t) (he : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (ho : ∀ i, ¬ Ends (M:=M) s t i) (x y : Copy L)
    (hx : x.orig = s) (hy : y.orig = t) (hxy : x.bits = y.bits) (A : Finset I) :
    IsOpenOptimum (numberedLabelling N) q s t
      (physicalPartition M L N netSym netIrr (cubic_numbering N) bc (⟨hst,q,he⟩) ho x A) := by
  obtain ⟨col,z,heq,hfeas,hobj,h₁,h₂,hz,hbest⟩ := splitLiteral_optimum N M L hst he bc ho x y hx hy hxy A
  refine ⟨z,hfeas,hobj,h₁,h₂,?_,hbest⟩
  intro c
  rw [hz]
  apply if_congr ?_ rfl rfl
  simp only [Finset.mem_map, Finset.mem_univ, true_and, physicalPartition, AM11.V98.fromOwners_passage]
  let own := chosenOwner M L N netSym netIrr A
  simp only [AM11.V98.fromOwners, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a,rfl⟩
    rw [heq]
    by_cases h : a = cell M L A x
    · exact .inl (congrArg (AM11.V98.fibres own) h)
    · exact .inr ⟨a,h,rfl⟩
  · rintro (h | ⟨a,_,h⟩)
    · exact ⟨cell M L A x,Subtype.ext ((heq _).trans h.symm)⟩
    · exact ⟨a,Subtype.ext ((heq _).trans h)⟩

/-- Arbitrary actual selected separator edges, with no labelling, matching,
cells, optimizer or upper bound given as an independent premise. -/
theorem family_of_actual_edges {s t : V} {q : E} (hst : s ≠ t) (he : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (e : I ↪ E) (outside : ∀ i, e i ≠ q)
    (sep : ∀ i, ∃ u v, G.ends (e i) = {u,v} ∧ SplitEdge (Adjacent G) u v) :
    ∃ (N : Numbering (adj := Adjacent G)) (M : SplitSpec (I:=I) (Adjacent G)) (L : SideLabels M)
      (x y : Copy L) (ho : ∀ i, ¬ Ends (M:=M) s t i),
      (∀ i, G.ends (e i) = {M.left i, M.right i}) ∧
      x.orig = s ∧ y.orig = t ∧ x.bits = y.bits ∧
      (cellGraph L).IsTree ∧ Fintype.card (Cells L) = Fintype.card I + 1 ∧
      let P := physicalPartition M L N netSym netIrr (cubic_numbering N) bc (⟨hst,q,he⟩) ho x
      (∀ A, IsOpenOptimum (numberedLabelling N) q s t (P A)) ∧
      Function.Injective P ∧
      (P ∅).closed = Finset.univ.image (fun v : V => points (TMask v)) ∧
      (∀ A B, CP07V98.radius (P A) (P B) = (2 * (A ∆ B).card : ℝ)) := by
  have hs : Adjacent G s t := ⟨hst,q,he⟩
  obtain ⟨ell,_,_⟩ := exists_bipolar_open_full hst he bc
  let N := numbering ell
  obtain ⟨M,hm⟩ := splitSpec_of_edges N bc e sep
  let L := labels M netSym (cubic_numbering N) bc
  have ho : ∀ i, ¬ Ends (M:=M) s t i := by
    intro i H
    apply outside i
    apply G.simple
    rcases H with ⟨hs',ht'⟩|⟨hs',ht'⟩
    · rw [hm,he,hs',ht']
    · rw [hm,he,hs',ht',Finset.pair_comm]
  obtain ⟨x,y,hx,hy,hxy,_,hrad,_,_,_,hinj⟩ := geometry_of_opening M L N netSym netIrr (cubic_numbering N) bc hs ho
  obtain ⟨htr,hc⟩ := opened_cell_tree L netSym netIrr (cubic_numbering N) bc hs ho
  exact ⟨N,M,L,x,y,ho,hm,hx,hy,hxy,htr,hc,
    physicalPartition_optimum N M L hst he bc ho x y hx hy hxy,hinj,
    empty_is_canonical M L N netSym netIrr (cubic_numbering N) bc hs ho x,hrad⟩

#print axioms physicalPartition_optimum
#print axioms family_of_actual_edges
end
end TIR2.AM13.Tree
