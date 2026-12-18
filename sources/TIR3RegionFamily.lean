import TIR3RegionWeightBinding

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.RegionConnectivity TIR3.RegionReadout
open TIR3.LocalRegionWeights

namespace TIR3.RegionFamily
variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] [DecidableEq J] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open TIR3.RegionWeightBinding

def Good (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
    (L : Labelling G) (D : Finset (V × Fin 4)) (R : Cells S → Prop) : Prop :=
  ((∀ u, (atVertex D u).card ≤ 1) ∧ (∃ c, R c) ∧ Conn (cellGraph S).Adj R ∧
    toPointSet (regionMask M S L R) = D) ∨
  ((∀ u, (atVertex D u).card ≠ 1) ∧ ∀ c, ¬ R c)

theorem exists_family (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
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
    (ho : ∀ i, ¬ Ends (M := M) s t i) :
    ∃ R : I → Cells S → Prop, ∀ i, 0 < z i → Good M S L (C i) (R i) := by
  classical
  have H (i : I) : ∃ R, 0 < z i → Good M S L (C i) R := by
    by_cases h : 0 < z i
    · rcases TIR3.CircuitRegionStart.classify L C z q s t st hq bc hcir hbal hz hcov hodd
          htight opt i h with ⟨v,hv⟩|⟨v,w,j,k,_,_,_,sep,hd⟩|⟨one,conn⟩
      · exact ⟨fun _ => False,fun _ => .inr ⟨fun u => hv ▸ trio_no_unit v u,fun _ => id⟩⟩
      · exact ⟨fun _ => False,fun _ => .inr ⟨fun u => hd ▸ residual_no_unit v w u sep.1.1 j k,fun _ => id⟩⟩
      · obtain ⟨R,hR,_⟩ := TIR3.ExactRegion.unique_connected_region L C z q s t st hq bc
          (fun i => (hcir i).1) (fun i => (hcir i).2.1) hbal hz hcov hodd htight opt
          M S complete ho i h one conn
        exact ⟨R,fun _ => .inl ⟨one,hR⟩⟩
    · exact ⟨fun _ => False,fun g => (h g).elim⟩
  exact ⟨fun i => Classical.choose (H i),fun i => Classical.choose_spec (H i)⟩

theorem bind_at_ports (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
    (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (R : I → Cells S → Prop) (hR : ∀ i, 0 < z i → Good M S L (C i) (R i))
    {u w : V} {e : E} (ell : Labels G u w e) (j l : Fin 3) (c d : Cells S)
    (own : ∀ a : Fin 3, L.port u a = (ell.edge u j).val →
      ∀ Q : Cells S → Prop, regionFlag M S L Q u a ↔ Q c)
    (other : ∀ a : Fin 3, L.port u a = (ell.edge u l).val →
      ∀ Q : Cells S → Prop, regionFlag M S L Q u a ↔ Q d) :
    let m := fun i => maskSubset (relabel L (toLabelling ell) (C i)) u
    weight m z (side j) = (∑ i, if R i c then z i else 0) ∧
      weight m z (boundary j l) = (∑ i, if R i c ∧ ¬ R i d then z i else 0) := by
  classical
  apply bind ell L C z hz M S R c d j l
  intro i hi
  rcases hR i hi with ⟨one,_,_,eq⟩|⟨bad,empty⟩
  · obtain ⟨a,ae,hA⟩ := flags_region_at_port M S L (C i) (R i) eq (ell.edge u j).property
    obtain ⟨b,be,hB⟩ := flags_region_at_port M S L (C i) (R i) eq (ell.edge u l).property
    exact .inl ⟨one u,hA.trans (own a ae (R i)),hB.trans (other b be (R i))⟩
  · exact .inr ⟨bad u,empty c⟩

end TIR3.RegionFamily

#print axioms TIR3.RegionFamily.exists_family
#print axioms TIR3.RegionFamily.bind_at_ports
