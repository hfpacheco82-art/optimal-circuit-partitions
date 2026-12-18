import TIR3RegionConnectivity

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.ActivePhysicalGraph TIR3.ActiveSides

namespace TIR3.PhysicalRegion
variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open TIR3.RegionConnectivity TIR3.CellSelection TIR3.CellActivation

theorem selected_region [Fintype J] [DecidableEq J] (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q : E) (s t : V) (st : s ≠ t)
    (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (hne : ∀ i, (C i).Nonempty)
    (hopen : ∀ i f, ∑ p ∈ C i, openSig L q p f = 0)
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s q = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1)
    (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (i : I) (hi : 0 < z i) (one : ∀ u, (atVertex (C i) u).card ≤ 1)
    (conn : ∀ d, Conn (A L (C i)) (fun x => (atVertex (C i) x).Nonempty ∧ x ≠ d)) :
    let R := region M S L (C i)
    (∃ c, R c) ∧ Conn (cellGraph S).Adj R ∧
      (∀ u, (atVertex (C i) u).Nonempty ↔ ∃ x : Copy S, x.orig = u ∧ R (cell M S x)) := by
  classical
  have closed := TIR3.OpeningTransport.close_column L q s t st hq (C i) (hopen i) (hbal i)
  have tight := TIR3.GlobalTightness.all_noneligible_tight L C z q s t st hq bc hne hopen
    hbal hz hcov hodd htight opt
  obtain ⟨ell,_,_,_,_⟩ := exists_bipolar_open_full st hq bc
  have cub := cubic_numbering (numbering ell)
  have ends (u : V) (f : E) (hf : f ∈ ports G u) : ∃ v, u ≠ v ∧ G.ends f = {u,v} := by
    obtain ⟨j,hj⟩ := (ell.edge u).surjective ⟨f,hf⟩
    have H := TIR3.NetworkLocalChart.port_ends ell u j
    rw [show (ell.edge u j).val = f from congrArg Subtype.val hj] at H
    exact H
  have mkA (u v : V) (g : E) (uv : u ≠ v) (he : G.ends g = {u,v})
      (hsup : (atVertex (C i) u).Nonempty)
      (hsides : ∀ f ∈ ports G u, f ≠ g → mass L C z u f = 1) :
      A L (C i) u v := by
    have p : g ∈ ports G u := (mem_ports G u g).mpr (by simp [he])
    have ha := activate_last_port L C z q s t st hq bc hne hopen hbal hz hcov hodd htight opt
      i hi u g p hsup (one u) hsides
    exact ⟨g,uv,he,ha,(same_activity L (C i) g u v uv he closed).symm.trans ha⟩
  have star (u : V) (unmatched : ∀ i, ¬ Endpoint M i u) (hsup : (atVertex (C i) u).Nonempty)
      (v : V) (huv : Adjacent G u v) : A L (C i) u v := by
    obtain ⟨uv,g,he⟩ := huv
    apply mkA u v g uv he hsup
    intro f hf _
    obtain ⟨w,_,hw⟩ := ends u f hf
    apply tight f u w hw
    by_cases fq : f = q
    · exact .inl fq
    · exact .inr (fun sep => (complete u w f hw fq sep).elim (fun j hj => unmatched j hj))
  have pair (j : J) (u v : V) (hEnds : Ends (M := M) u v j)
      (hsup : (atVertex (C i) u).Nonempty) : A L (C i) u v := by
    have hSep : SplitEdge (Adjacent G) u v := by
      rcases hEnds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact M.edge j
      · exact TIR3.NonseparatorConnected.split_symm (Adjacent G) (netSym (G := G)) (M.edge j)
    obtain ⟨uv,g,he⟩ := hSep.1
    apply mkA u v g uv he hsup
    intro f hf fg
    obtain ⟨w,_,hw⟩ := ends u f hf
    apply tight f u w hw
    right
    intro hW
    have eqw := split_edge_matching (Adjacent G) (netSym (G := G)) (netIrr (G := G)) cub bc hSep hW
    exact fg (G.simple (hw.trans (eqw ▸ he).symm))
  have Cn := selected_cells_connected M S L (C i) closed bc cub one conn star
  have some_copy (u : V) (hu : (atVertex (C i) u).Nonempty) :
      ∃ x : Copy S, x.orig = u ∧ chosen M S L (C i) x := by
    by_cases H : ∃ j, Endpoint M j u
    · obtain ⟨j,hj⟩ := H
      have ex : ∃ v, Ends (M := M) u v j :=
        hj.elim (fun h => ⟨M.right j,.inl ⟨h,rfl⟩⟩) (fun h => ⟨M.left j,.inr ⟨h,rfl⟩⟩)
      obtain ⟨v,hv⟩ := ex
      obtain ⟨w,wv,uw⟩ := second_neighbour L (C i) closed bc (pair j u v hv hu) (one u)
      let b := S.side j w
      obtain ⟨x,y,hx,_,_,bit⟩ := pair_copies M S hv b
      refine ⟨x,hx,chosen_of_read M S L (C i) (hx.symm ▸ hj) ?_⟩
      rw [hx,bit]
      exact ⟨w,not_endpoint_of_other M hv (A_adj uw) wv,rfl,uw⟩
    · exact ⟨defaultCopy S u,rfl,hu,fun j hj => (H ⟨j,hj⟩).elim⟩
  have each (u : V) : (atVertex (C i) u).Nonempty ↔
      ∃ x : Copy S, x.orig = u ∧ region M S L (C i) (cell M S x) := by
    constructor
    · rintro hu
      obtain ⟨x,hx,h⟩ := some_copy u hu
      exact ⟨x,hx,x,rfl,h⟩
    · rintro ⟨x,hx,y,eq,hY⟩
      have bitEq : y.bits = x.bits := congrArg Subtype.val eq
      have hX := (physical_whole_cell L C z q s t st hq bc hne hopen hbal hz hcov hodd
        htight opt M S complete ho i hi one conn y x bitEq).mp hY
      exact hx ▸ hX.1
  obtain ⟨⟨u,j⟩,hp⟩ := hne i
  have hu : (atVertex (C i) u).Nonempty := ⟨(u,j),by simp [atVertex,hp]⟩
  obtain ⟨x,_,hx⟩ := some_copy u hu
  exact ⟨⟨cell M S x,x,rfl,hx⟩,Cn,each⟩

end TIR3.PhysicalRegion

#print axioms TIR3.PhysicalRegion.selected_region
