import TIR3RemainingColumn
import TIR3ActivePhysicalGraph

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.DoubleCharge

namespace TIR3.CircuitRegionStart
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem classify (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q : E) (s t : V) (st : s ≠ t)
    (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (hcir : ∀ i, _root_.M08.V85.Circuit (openSig L q) (C i))
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s q = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1)
    (i : I) (hi : 0 < z i) :
    (∃ u, C i = toPointSet (singleTrio u)) ∨
    (∃ (u v : V) (j k : Fin 3), G.ends (L.port u j) = {u,v} ∧
      L.port u j = L.port v k ∧ L.port u j ≠ q ∧ SplitEdge (Adjacent G) u v ∧
      C i = TIR3.ExactLocalPieces.pairAt u j ∪ TIR3.ExactLocalPieces.pairAt v k) ∨
    ((∀ u, (atVertex (C i) u).card ≤ 1) ∧
      ∀ d, Conn (TIR3.ActivePhysicalGraph.A L (C i))
        (fun v => (atVertex (C i) v).Nonempty ∧ v ≠ d)) := by
  classical
  rcases TIR3.RemainingColumn.classify L C z q s t st hq bc hcir hbal hz hcov hodd htight opt i hi with t|r|⟨hc,f,u,v,uv,he,ht,ha⟩
  · exact .inl t
  · exact .inr (.inl r)
  · refine .inr (.inr ⟨hc,fun d => ?_⟩)
    have closed (p : I) := TIR3.OpeningTransport.close_column L q s t st hq (C p) (hcir p).2.1 (hbal p)
    exact TIR3.ActivePhysicalGraph.survives_deletion L C z (fun p => (hcir p).1) closed hz hcov
      ((reduced_incidence_iff L C z).mp hodd) opt bc i hi f u v uv he ht ha d

end TIR3.CircuitRegionStart

#print axioms TIR3.CircuitRegionStart.classify
