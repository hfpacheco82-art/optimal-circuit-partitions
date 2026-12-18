import TIR3CellSelection

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.ActivePhysicalGraph TIR3.ActiveSides

namespace TIR3.CellActivation
variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

private theorem type_flag1 : ∀ k : Fin 16,
    (k = 1 ∨ k = 4 ∨ k = 8) → flag k 1 = 1 := by decide
private theorem type_flag2 : ∀ k : Fin 16,
    (k = 1 ∨ k = 2 ∨ k = 8) → flag k 2 = 1 := by decide
private theorem star_flag : ∀ j : Fin 3, flag 8 j = 1 := by decide
private theorem many : ∀ k : Fin 16, (k = 7 ∨ k = 10 ∨ k = 12) →
    1 < (∑ j : Fin 4, bit k j.val) := by decide

theorem activate_last_port (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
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
    (i : I) (hi : 0 < z i) (u : V) (g : E) (hg : g ∈ ports G u)
    (hu : (atVertex (C i) u).Nonempty) (one : (atVertex (C i) u).card ≤ 1)
    (tightOthers : ∀ f ∈ ports G u, f ≠ g → mass L C z u f = 1) :
    active L u g (C i) = 1 := by
  classical
  obtain ⟨e,w,ell,ht0,_,hall,h1,h2⟩ :=
    TIR3.NetworkLocalChart.network_chart L C z q s t st hq bc hne hopen
      hbal hz hcov hodd htight opt u
  obtain ⟨j,hj⟩ := (ell.edge u).surjective ⟨g,hg⟩
  have hjv : (ell.edge u j).val = g := congrArg Subtype.val hj
  let D := relabel L (toLabelling ell) (C i)
  let k := maskSubset D u
  have read (l : Fin 3) : (flag k l : ℝ) = active L u (ell.edge u l).val (C i) := by
    dsimp only [k]
    rw [flag_active u e u w ell,active,show D = relabel L (toLabelling ell) (C i) from rfl,relabel_half]
    rfl
  have count : (∑ l : Fin 4, bit k l.val) = (atVertex (C i) u).card := by
    rw [show (∑ l : Fin 4, bit k l.val) = (atVertex D u).card from bits_card D u,
      show D = relabel L (toLabelling ell) (C i) from rfl,reindex_local,relabel,Finset.card_map]
  have nk : k ≠ 0 := by
    intro eq
    rw [eq,show (∑ l : Fin 4, bit 0 l.val) = 0 by decide] at count
    exact (Nat.ne_of_lt (Finset.card_pos.mpr hu)) count
  have small : ¬ (k = 7 ∨ k = 10 ∨ k = 12) := fun h =>
    (not_lt_of_ge one) ((many k h).trans_eq count)
  have others (l : Fin 3) (hl : l ≠ j) : mass L C z u (ell.edge u l).val = 1 := by
    apply tightOthers _ (ell.edge u l).property
    intro H
    exact hl ((ell.edge u).injective (Subtype.ext (H.trans hjv.symm)))
  have F : flag k j = 1 := by
    have choices : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases choices j with h|h|h
    · have hA := others 1 (h.symm ▸ (by decide : (1 : Fin 3) ≠ 0))
      have hB := others 2 (h.symm ▸ (by decide : (2 : Fin 3) ≠ 0))
      obtain ⟨_,_,H⟩ := hall ⟨hA,hB⟩
      have K : k = 0 ∨ k = 7 ∨ k = 8 := H i hi
      have eK := (K.resolve_left nk).resolve_left (fun hn => small (.inl hn))
      rw [eK]
      exact star_flag j
    · have hB := others 2 (h.symm ▸ (by decide : (2 : Fin 3) ≠ 1))
      obtain ⟨_,_,_,_,_,_,_,_,H⟩ := h2 hB
      have K : TIR3.LocalSupport.types 1 4 10 k := H i hi
      have h10 : k ≠ 10 := fun e => small (.inr (.inl e))
      have h7 : k ≠ 7 := fun e => small (.inl e)
      rw [h]
      apply type_flag1
      unfold TIR3.LocalSupport.types at K
      exact (K.resolve_left nk).elim Or.inl (fun R =>
        Or.inr (R.elim Or.inl (fun T => Or.inr ((T.resolve_left h7).resolve_right h10))))
    · have hA := others 1 (h.symm ▸ (by decide : (1 : Fin 3) ≠ 2))
      obtain ⟨_,_,_,_,_,_,_,_,H⟩ := h1 hA
      have K : TIR3.LocalSupport.types 1 2 12 k := H i hi
      have h12 : k ≠ 12 := fun e => small (.inr (.inr e))
      have h7 : k ≠ 7 := fun e => small (.inl e)
      rw [h]
      apply type_flag2
      unfold TIR3.LocalSupport.types at K
      exact (K.resolve_left nk).elim Or.inl (fun R =>
        Or.inr (R.elim Or.inl (fun T => Or.inr ((T.resolve_left h7).resolve_right h12))))
  rw [← hjv,← read,F,Nat.cast_one]

theorem physical_whole_cell [Fintype J] [DecidableEq J] (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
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
    (conn : ∀ d, Conn (A L (C i)) (fun x => (atVertex (C i) x).Nonempty ∧ x ≠ d))
    (x y : Copy S) (eq : x.bits = y.bits) :
    TIR3.CellSelection.chosen M S L (C i) x ↔ TIR3.CellSelection.chosen M S L (C i) y := by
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
  apply TIR3.CellSelection.whole_cell M S L (C i) cub bc ⟨st,q,hq⟩ ho _ _ _ x y eq
  · intro u unmatched hsup v huv
    obtain ⟨uv,g,he⟩ := huv
    apply mkA u v g uv he hsup
    intro f hf _
    obtain ⟨w,_,hw⟩ := ends u f hf
    apply tight f u w hw
    by_cases fq : f = q
    · exact .inl fq
    · exact .inr (fun sep => (complete u w f hw fq sep).elim (fun j hj => unmatched j hj))
  · intro j u v b hEnds rd
    have hSep : SplitEdge (Adjacent G) u v := by
      rcases hEnds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact M.edge j
      · exact TIR3.NonseparatorConnected.split_symm (Adjacent G) (netSym (G := G)) (M.edge j)
    obtain ⟨uv,g,he⟩ := hSep.1
    obtain ⟨a,_,_,act⟩ := rd
    apply mkA u v g uv he (incident_support L (C i) act)
    intro f hf fg
    obtain ⟨w,_,hw⟩ := ends u f hf
    apply tight f u w hw
    right
    intro hW
    have eqw := split_edge_matching (Adjacent G) (netSym (G := G)) (netIrr (G := G)) cub bc hSep hW
    exact fg (G.simple (hw.trans (eqw ▸ he).symm))
  · intro j u v b hEnds act
    exact equal_reads_on_pair M S L (C i) closed bc one conn hEnds act b

end TIR3.CellActivation

#print axioms TIR3.CellActivation.activate_last_port

#print axioms TIR3.CellActivation.physical_whole_cell
