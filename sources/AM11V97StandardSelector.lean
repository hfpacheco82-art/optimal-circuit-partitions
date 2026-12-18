import AM11V97Selector

namespace TIR2.AM11.V97
open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators TIR2.Amigo05.V70
open TIR2.V87 TIR2.V87.NetworkOpening TIR2.M08.V88
noncomputable section
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J] (T : SimpleGraph J)
variable [Fintype T.edgeSet]

def assemblyGraph (pos : ∀ j, 0 < Fintype.card (Inc T j)) : SimpleGraph (PV T) where
  Adj := glued (assembly T pos)
  symm := glued_symm (assembly T pos)
  loopless := glued_irrefl (assembly T pos)

noncomputable instance assemblyPointDecidable : DecidableEq (PV T) := Classical.decEq _
noncomputable instance assemblyEdgesFinite (pos : ∀ j, 0 < Fintype.card (Inc T j)) :
    Fintype (assemblyGraph T pos).edgeSet := Fintype.ofFinite _
noncomputable instance assemblyEdgesDecidable (pos : ∀ j, 0 < Fintype.card (Inc T j)) :
    DecidableEq (assemblyGraph T pos).edgeSet := Classical.decEq _

/-- This type uses precisely the graph and opening of the physical witness. -/
def AssemblyFibre (pos : ∀ j, 0 < Fintype.card (Inc T j)) (l : Leaf T) : Prop :=
  let R := assemblyGraph T pos
  let G := graphNetwork R (assembly_cubic T pos)
  let s : PV T := .inr (l,1)
  let t : PV T := .inr (l,2)
  let q : R.edgeSet := ⟨s(s,t),(SimpleGraph.mem_edgeSet R).mpr (assembly_opening T pos l)⟩
  let hst := R.ne_of_adj (assembly_opening T pos l)
  let he : G.ends q = {s,t} := physicalEnds_pair R q rfl
  ∃ (ell : Labels G s t q) (o : BipolarData (incidence ell hst he)),
    ∀ b : T.edgeSet → Bool, ∃ z : SelectorMasks (incidence ell hst he),
      FullRows z ∧ ∀ e : R.edgeSet,
        PhysicalReadout.physical ell hst he o z e =
          if ∃ i : T.edgeSet, b i = true ∧ e.val = s(ifc T i false,ifc T i true)
          then 1 else 0

/-- Add this fibre to standard_tree_witness for its very same selected
layout, separator pairs and chosen leaf. No new admissibility assumption. -/
theorem assembly_full_fibre (hconn : T.Connected) (pos : ∀ j, 0 < Fintype.card (Inc T j))
    (bridge : ∀ e : T.edgeSet, T.IsBridge e.val) (l : Leaf T) :
    AssemblyFibre T pos l := by
  exact graphNetwork_full_fibre (assemblyGraph T pos) (assembly_cubic T pos)
    (assemblySpec T pos bridge) (glued_biconn (assembly T pos) hconn)
    (assembly_opening T pos l) (opening_unmarked T pos l bridge)

theorem standard_tree_full_fibre (ht : T.IsTree) (hm : 0 < Fintype.card T.edgeSet) :
    ∃ (pos : ∀ j, 0 < Fintype.card (Inc T j)) (l : Leaf T),
      AssemblyFibre T pos l := by
  obtain ⟨pos,bridge,l,_⟩ := standard_tree_witness T ht hm
  exact ⟨pos,l,assembly_full_fibre T ht.isConnected pos bridge l⟩

#print axioms assembly_full_fibre
#print axioms standard_tree_full_fibre
end
end TIR2.AM11.V97
