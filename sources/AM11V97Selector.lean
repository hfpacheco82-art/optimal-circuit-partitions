import AM11V97Network
import AM11V97StandardWitness
import M08V88CubeNetwork

namespace TIR2.AM11.V97
open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators TIR2.Amigo05.V70
open TIR2.V87 TIR2.V87.NetworkOpening
open TIR2.M08.V88
noncomputable section
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : SimpleGraph V) [Fintype R.edgeSet]
variable (cub : Cubic R.Adj)

theorem graphNetwork_biconn (h : Biconn R.Adj) : Biconn (Adjacent (graphNetwork R cub)) := by
  intro u x y hx hy
  have p := h u x y hx hy
  clear hx hy h
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih => exact ih.tail ⟨hl.1,hl.2.1,(network_adj R cub _ _).mpr hl.2.2⟩

def networkSplit {I : Type*} (M : SplitSpec (I:=I) R.Adj) :
    SplitSpec (I:=I) (Adjacent (graphNetwork R cub)) where
  left := M.left
  right := M.right
  distinct := M.distinct
  disjoint := M.disjoint
  edge i := ⟨(network_adj R cub _ _).mpr (M.edge i).1,fun h => (M.edge i).2 (by
    intro x y hx hy
    have H := h x y hx hy
    clear hx hy h
    induction H with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hl ih => exact ih.tail ⟨hl.1,hl.2.1,(network_adj R cub _ _).mp hl.2.2⟩)⟩

/-- Full occurrence, parity and selector-fibre constraints on the same
built network, with the physical readout for every choice of separators. -/
theorem graphNetwork_full_fibre {I : Type*} [Fintype I] [DecidableEq I]
    (M : SplitSpec (I:=I) R.Adj) (bc : Biconn R.Adj) {s t : V} (hs : R.Adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) :
    let G := graphNetwork R cub
    let q : R.edgeSet := ⟨s(s,t),(SimpleGraph.mem_edgeSet R).mpr hs⟩
    let hst := R.ne_of_adj hs
    let he : G.ends q = {s,t} := physicalEnds_pair R q rfl
    ∃ (ell : Labels G s t q) (o : BipolarData (incidence ell hst he)),
      ∀ b : I → Bool, ∃ z : SelectorMasks (incidence ell hst he),
        FullRows z ∧ ∀ e : R.edgeSet,
          PhysicalReadout.physical ell hst he o z e =
            if ∃ i : I, b i = true ∧ e.val = s(M.left i,M.right i) then 1 else 0 := by
  classical
  intro G q hst he
  let M' := networkSplit R cub M
  have B : Biconn (Adjacent G) := graphNetwork_biconn R cub bc
  obtain ⟨ell,⟨o⟩⟩ := exists_bipolar_labels G hst he B
  refine ⟨ell,o,fun b => ?_⟩
  let Mh := subSplit M' b
  have hno : ∀ i, ¬ Ends (M := Mh) s t i := fun i => hopen i.val
  obtain ⟨z,hz,hread⟩ := selector_graph_partition_exists ell hst he Mh B hno o
  refine ⟨z,hz,fun e => ?_⟩
  rw [hread]
  have H (i : I) : G.ends e = {M.left i,M.right i} ↔ e.val = s(M.left i,M.right i) := by
    constructor
    · intro he'
      change physicalEnds R e = {M.left i,M.right i} at he'
      apply (Sym2.mem_and_mem_iff (M.distinct i)).mp
      exact ⟨(physicalEnds_mem R e _).mp (by simp [he']),
        (physicalEnds_mem R e _).mp (by simp [he'])⟩
    · exact physicalEnds_pair R e
  have H' : (∃ i : {i : I // b i=true}, G.ends e = {Mh.left i,Mh.right i}) ↔
      ∃ i : I, b i = true ∧ e.val = s(M.left i,M.right i) := by
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i.val,i.property,(H i.val).mp hi⟩
    · rintro ⟨i,hi,hh⟩; exact ⟨⟨i,hi⟩,(H i).mpr hh⟩
  exact if_congr H' rfl rfl

#print axioms graphNetwork_full_fibre
end
end TIR2.AM11.V97
