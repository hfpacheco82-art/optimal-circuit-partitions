import M08V87BipolarLabels
import AM11V97Assembly

namespace TIR2.AM11.V97
open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators TIR2.Amigo05.V70
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : SimpleGraph V)
local notation "Edges" => R.edgeSet

def physicalEnds (e : Edges) : Finset V := {e.val.out.1,e.val.out.2}
theorem physicalEnds_mem (e : Edges) (v : V) :
    v ∈ physicalEnds R e ↔ v ∈ e.val := by
  have H : s(e.val.out.1,e.val.out.2) = e.val := e.val.out_eq
  conv_rhs => rw [← H]
  simp only [physicalEnds,Finset.mem_insert,Finset.mem_singleton,Sym2.mem_iff]

theorem physicalEnds_pair (e : Edges) {v w : V} (h : e.val = s(v,w)) :
    physicalEnds R e = {v,w} := by
  ext u
  rw [physicalEnds_mem, h]
  simp

theorem physicalEnds_distinct (e : Edges) : e.val.out.1 ≠ e.val.out.2 := by
  have H := e.property
  rw [← show s(e.val.out.1,e.val.out.2) = e.val from e.val.out_eq] at H
  exact R.ne_of_adj ((SimpleGraph.mem_edgeSet R).mp H)

theorem physicalEnds_inj : Function.Injective (physicalEnds R) := by
  intro a b h
  apply Subtype.ext
  have N : a.val.out.1 ∈ b.val ∧ a.val.out.2 ∈ b.val := by
    constructor
    · exact (physicalEnds_mem R b _).mp (h ▸ (by simp [physicalEnds] :
        a.val.out.1 ∈ physicalEnds R a))
    · exact (physicalEnds_mem R b _).mp (h ▸ (by simp [physicalEnds] :
        a.val.out.2 ∈ physicalEnds R a))
  have J := (Sym2.mem_and_mem_iff (physicalEnds_distinct R a)).mp N
  exact (show s(a.val.out.1,a.val.out.2) = a.val from a.val.out_eq).symm.trans J.symm

def edgesAt (v : V) : {e : Edges // v ∈ physicalEnds R e} ≃ {w : V // R.Adj v w} :=
  let f : {e : Edges // v ∈ physicalEnds R e} ≃ R.incidenceSet v :=
    ⟨fun e => ⟨e.val.val,(SimpleGraph.edge_mem_incidenceSet_iff R).mpr
          ((physicalEnds_mem R e.val v).mp e.property)⟩,
      fun e => ⟨⟨e.val,e.property.1⟩,(physicalEnds_mem R ⟨e.val,e.property.1⟩ v).mpr
          ((SimpleGraph.edge_mem_incidenceSet_iff R).mp e.property)⟩,
      fun _ => rfl,fun _ => rfl⟩
  f.trans (R.incidenceSetEquivNeighborSet v)

variable [edgeF : Fintype R.edgeSet]

/-- Port model for the same simple cubic graph, using actual undirected edges. -/
def graphNetwork (cub : Cubic R.Adj) : Network V Edges where
  ends := physicalEnds R
  loopless e := Finset.card_pair (physicalEnds_distinct R e)
  simple := physicalEnds_inj R
  cubic v := by
    classical
    let N := numberingOfCubic cub
    let f : Fin 3 → {w : V // R.Adj v w} := fun i =>
      ⟨N.nbr v i,adjPort N v i⟩
    have H : Function.Bijective f :=
      ⟨fun _ _ h => N.inject v (congrArg Subtype.val h),
        fun w => by
          obtain ⟨i,hi⟩ := (N.adjNbr v w.val).mp w.property
          exact ⟨i,Subtype.ext hi⟩⟩
    let F := (edgesAt R v).trans (Equiv.ofBijective f H).symm
    have h := Fintype.card_congr F
    simpa only [Fintype.card_subtype,Fintype.card_fin] using h

theorem network_adj (cub : Cubic R.Adj) (v w : V) :
    Adjacent (graphNetwork R cub) v w ↔ R.Adj v w := by
  constructor
  · rintro ⟨hne,e,he⟩
    change physicalEnds R e = {v,w} at he
    have hv : v ∈ e.val := (physicalEnds_mem R e _).mp (by simp [he])
    have hw : w ∈ e.val := (physicalEnds_mem R e _).mp (by simp [he])
    have H := (Sym2.mem_and_mem_iff hne).mp ⟨hv,hw⟩
    exact (SimpleGraph.mem_edgeSet R).mp (H ▸ e.property)
  · intro h
    let e : Edges := ⟨s(v,w),(SimpleGraph.mem_edgeSet R).mpr h⟩
    exact ⟨R.ne_of_adj h,e,physicalEnds_pair R e rfl⟩

#print axioms graphNetwork
#print axioms network_adj
end
end TIR2.AM11.V97
