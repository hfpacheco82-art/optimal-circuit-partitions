import WB03Positions
import CP07V99Triples
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (S : Finset V) (a : Fin 3 ≃ {v : V // v ∈ S})
noncomputable def boundaryFibreEquiv {ps : List Group}
    (q : Fin ps.length ≃ Components G S)
    (hq : ∀ j, ps.get j = componentTriple G S a (q j))
    (v : Fin 3) (j : Fin ps.length) :
    Positions (boundary 3 ps) (v.val,3+j.val) ≃
      {e : E // e ∈ componentPorts G S (q j) (a v).val} :=
  Fintype.equivOfCardEq (by
    rw [positions_card,boundary_count,hq,Fintype.card_coe]
    fin_cases v <;> simp [componentTriple,Group.ports,List.count_replicate])
noncomputable def allBoundaryFibres {ps : List Group}
    (q : Fin ps.length ≃ Components G S)
    (hq : ∀ j, ps.get j = componentTriple G S a (q j)) :
    (Σ x : Fin 3 × Fin ps.length, Positions (boundary 3 ps) (x.1.val,3+x.2.val)) ≃
    (Σ x : Fin 3 × Fin ps.length, {e : E // e ∈ componentPorts G S (q x.2) (a x.1).val}) :=
  Equiv.sigmaCongrRight (fun x => boundaryFibreEquiv G S a q hq x.1 x.2)
end TIR2.CP07.V99.WB03
