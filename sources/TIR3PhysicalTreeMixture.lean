import TIR3PhysicalRegionWeights
import TIR3RegionMixtureNormalize
import TIR3MixtureUnitaryColumns

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.RegionConnectivity TIR3.RegionReadout
open TIR3.LocalRegionWeights

namespace TIR3.PhysicalTreeMixture
variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] [DecidableEq J] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000

open TIR3.RegionWeightBinding TIR3.RegionFamily

open TIR3.TreeConvexCover TIR3.TreePartitionExtract TIR3.TreeMixtureReadout

theorem mixture (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q : E) (s t : V) (st : s ≠ t)
    (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (hcir : ∀ i, _root_.M08.V85.Circuit (openSig L q) (C i))
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s q = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1)
    (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i) (inj : Function.Injective C) :
    ∃ (R : I → Cells S → Prop) (p : Finset I → ℝ),
      (∀ i, 0 < z i → Good M S L (C i) (R i)) ∧
      (∀ P, 0 < p P → ∀ i ∈ P, 0 < z i ∧ (∃ c, R i c) ∧ Conn (cellGraph S).Adj (R i)) ∧
      Mix R (fun i => if ∃ c, R i c then z i else 0) 1 p ∧
      (∀ (a : J) (f : E), G.ends f = {M.left a,M.right a} → ∀ b : Bool,
        (∑ P : Finset I, if cut R P (bridgeVertex S a b) (bridgeVertex S a (!b)) then p P else 0) =
          (mass L C z (M.left a) f - 1) / 2) ∧
      (∀ i, (∑ P : Finset I, if (∃ k : PieceIndex (restrictLabels M S (TIR3.PartitionCut.split M S R P)),
        toPointSet (allColumn (TIR3.NumberingRoundtrip.fromLabelling L) (netSym (G := G)) (.inl k)) = C i)
      then p P else 0) = if (∃ c, R i c) then z i else 0) := by
  classical
  obtain ⟨R,hR,cover,xc⟩ := TIR3.PhysicalRegionWeights.network_weights L C z q s t st hq bc hcir hbal
    hz hcov hodd htight opt M S complete ho
  obtain ⟨aux,_,_,_,_⟩ := exists_bipolar_open_full st hq bc
  have cub := cubic_numbering (numbering aux)
  have T := (opened_cell_tree S (netSym (G := G)) (netIrr (G := G)) cub bc
    (show Adjacent G s t from ⟨st,q,hq⟩) ho).1
  have conn (i : I) (h : 0 < z i) : Conn (cellGraph S).Adj (R i) := by
    rcases hR i h with ⟨_,_,conn,_⟩|⟨_,empty⟩
    · exact conn
    · exact fun a _ ha _ => (empty a ha).elim
  obtain ⟨p,hp,hpos,hcut⟩ := TIR3.RegionMixtureNormalize.tree_law (cellGraph S) T z R hz conn cover
  let Q := TIR3.RegionMixtureNormalize.kept z R
  have good (i : I) (hi : 0 < z i) : Good M S L (C i) (Q i) := by
    change Good M S L (C i) (TIR3.RegionMixtureNormalize.kept z R i)
    rw [TIR3.RegionMixtureNormalize.kept_eq z R i hi]
    exact hR i hi
  refine ⟨Q,p,good,hpos,hp,?_,?_⟩
  · intro a f ef b
    exact (hcut (bridgeVertex S a b) (bridgeVertex S a (!b))).trans (xc a f ef b)
  · intro i
    apply TIR3.MixtureUnitaryColumns.unitary_column_mass M S C inj L Q bc
      (show Adjacent G s t from ⟨st,q,hq⟩) ho _ p hp _ i
    intro P hP j hj
    obtain ⟨hpos,nonempty,conn⟩ := hpos P hP j hj
    rcases good j hpos with ⟨_,_,_,eq⟩|⟨_,n⟩
    · exact ⟨nonempty,conn,eq⟩
    · obtain ⟨c,hc⟩ := nonempty
      exact (n c hc).elim

end TIR3.PhysicalTreeMixture

#print axioms TIR3.PhysicalTreeMixture.mixture
