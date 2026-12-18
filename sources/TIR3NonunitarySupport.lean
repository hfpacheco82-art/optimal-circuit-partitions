import TIR3CutIndicators

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88

namespace TIR3.NonunitarySupport
variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] [DecidableEq J] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

theorem pair_in_catalogue (L : Labelling G) (M : SplitSpec (I := J) (Adjacent G))
    (q : E) (bc : Biconn (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    {u v : V} {f : E} (he : G.ends f = {u,v}) (fq : f ≠ q) (sep : SplitEdge (Adjacent G) u v) :
    ∃ a : J, Ends (M := M) u v a := by
  obtain ⟨a,ha⟩ := complete u v f he fq sep
  have cub := cubic_numbering (fromLabelling L)
  rcases ha with hl|hr
  · have H : SplitEdge (Adjacent G) u (M.right a) := hl.symm ▸ M.edge a
    have e := split_edge_matching (Adjacent G) (netSym (G := G)) (netIrr (G := G)) cub bc sep H
    exact ⟨a,.inl ⟨hl,e⟩⟩
  · have H : SplitEdge (Adjacent G) u (M.left a) := hr.symm ▸
      TIR3.NonseparatorConnected.split_symm (Adjacent G) (netSym (G := G)) (M.edge a)
    have e := split_edge_matching (Adjacent G) (netSym (G := G)) (netIrr (G := G)) cub bc sep H
    exact ⟨a,.inr ⟨hr,e⟩⟩

theorem original (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q : E) (s t : V) (st : s ≠ t)
    (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (hcir : ∀ i, _root_.M08.V85.Circuit (openSig L q) (C i))
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((TIR3.IncidenceReduced.row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s q = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1)
    (M : SplitSpec (I := J) (Adjacent G))
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (i : I) (hi : 0 < z i) (nu : ¬ Unit (C i)) :
    (∃ a, C i = TIR3.NonunitaryMasks.residual M L a) ∨ ∃ v, C i = toPointSet (singleTrio v) := by
  rcases TIR3.CircuitRegionStart.classify L C z q s t st hq bc hcir hbal hz hcov hodd
    htight opt i hi with tri|⟨u,v,j,k,he,eq,fq,sep,hD⟩|⟨unit,_⟩
  · exact .inr tri
  · obtain ⟨a,ha⟩ := pair_in_catalogue L M q bc complete he fq sep
    exact .inl ⟨a,hD.trans (TIR3.NonunitaryMasks.residual_pair M L a sep.1.1 ha
      j k (L.port u j) he rfl eq.symm).symm⟩
  · exact (nu unit).elim

end TIR3.NonunitarySupport
#print axioms TIR3.NonunitarySupport.original
