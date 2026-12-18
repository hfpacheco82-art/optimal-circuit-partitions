import TIR3ExactLocalPieces

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.DoubleCharge

namespace TIR3.RemainingColumn
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def bits (k : Fin 16) := ∑ j : Fin 4, bit k j.val

theorem trio_of_card (D : Finset (V × Fin 4)) (v : V)
    (hs : (v,3) ∉ D) (hc : (atVertex D v).card = 3) : maskSubset D v = 7 := by
  have B : ∀ k : Fin 16, bit k 3 = 0 → bits k = 3 → k = 7 := by decide
  apply B
  · have H := bit_maskSubset D v 3
    simpa [hs] using H
  · exact (bits_card D v).trans hc

theorem trio_mem (D : Finset (V × Fin 4)) (v : V) (h : maskSubset D v = 7)
    (j : Fin 4) (hj : j ≠ 3) : (v,j) ∈ D := by
  have T : ∀ a : Fin 4, a ≠ 3 → bit 7 a.val = 1 := by decide
  have H := bit_maskSubset D v j
  rw [h,T j hj] at H
  by_contra hn
  simp [hn] at H

def types (k : Fin 16) : Prop :=
  k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7 ∨ k = 8 ∨ k = 10 ∨ k = 12

instance (k : Fin 16) : Decidable (types k) := by unfold types; infer_instance

private theorem left_types (a : Fin 16) : TIR3.LocalSupport.types 1 2 12 a → types a := by
  intro h; simp only [TIR3.LocalSupport.types,types] at h ⊢; tauto
private theorem right_types (a : Fin 16) : TIR3.LocalSupport.types 1 4 10 a → types a := by
  intro h; simp only [TIR3.LocalSupport.types,types] at h ⊢; tauto

private theorem type_info : ∀ k : Fin 16, types k →
    bits k ≤ 1 ∨ (k = 7 ∧ bits k = 3 ∧ bit k 3 = 0) ∨ (k = 10 ∨ k = 12) := by decide

private theorem two_flags : ∀ k : Fin 16, bits k = 1 →
    ∃ a b : Fin 3, a ≠ b ∧ flag k a = 1 ∧ flag k b = 1 := by decide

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
      ∃ (f : E) (u v : V), u ≠ v ∧ G.ends f = {u,v} ∧
        mass L C z u f = 1 ∧ active L u f (C i) = 1) := by
  classical
  have hne (p : I) := (hcir p).1
  have hopen (p : I) := (hcir p).2.1
  have data (u : V) := TIR3.NetworkLocalChart.network_chart L C z q s t st hq bc hne
    hopen hbal hz hcov hodd htight opt u
  by_cases many : ∃ u, 1 < (atVertex (C i) u).card
  · obtain ⟨u,hu⟩ := many
    obtain ⟨e,w,ell,_,ht,_,hl,hr⟩ := data u
    let D := relabel L (toLabelling ell) (C i)
    let k := maskSubset D u
    have card : bits k = (atVertex (C i) u).card := by
      rw [show bits k = (atVertex D u).card from bits_card D u,show D = relabel L (toLabelling ell) (C i) from rfl,reindex_local,relabel,Finset.card_map]
    have K : types k := by
      rcases ht with h|h
      · obtain ⟨_,_,_,_,_,_,_,_,H⟩ := hl h
        exact left_types _ (H i hi)
      · obtain ⟨_,_,_,_,_,_,_,_,H⟩ := hr h
        exact right_types _ (H i hi)
    rcases (type_info k K).resolve_left (fun h => (not_le_of_gt hu) (card ▸ h)) with ⟨_,hc,hs⟩|hh
    · have hnot : (u,3) ∉ C i := by
        intro hm
        have hP : (u,3) ∈ D := (reindex_star L (toLabelling ell) (C i) u).mpr hm
        have H := bit_maskSubset D u 3
        rw [if_pos hP] at H
        exact (by decide : (0 : ℕ) ≠ 1) (hs.symm.trans H)
      exact .inl ⟨u,TIR3.ExactLocalPieces.trio_forces_trio L q (C i) u (hcir i)
        (trio_mem _ _ (trio_of_card _ _ hnot (card.symm.trans hc)))⟩
    · have H := (double_iff_physical D u).mp (.inr hh)
      have hd : (u,3) ∈ C i ∧ (atVertex (C i) u).card = 2 :=
        ⟨(reindex_star _ _ _ _).mp H.1,card.symm.trans ((bits_card D u).trans H.2)⟩
      exact .inr (.inl ⟨u,TIR3.ExactLocalPieces.double_forces_residual L C z q s t st hq bc
        hcir hbal hz hcov hodd htight opt i hi u hd⟩)
  · have one (u : V) : (atVertex (C i) u).card ≤ 1 := le_of_not_gt (fun H => many ⟨u,H⟩)
    refine .inr (.inr ⟨one,?_⟩)
    obtain ⟨⟨u,j⟩,hp⟩ := hne i
    have uv : (u,j) ∈ atVertex (C i) u := by simp [atVertex,hp]
    have card1 : (atVertex (C i) u).card = 1 := by
      have H := Finset.card_pos.mpr ⟨_,uv⟩
      have hh := one u
      omega
    obtain ⟨e,w,ell,_⟩ := data u
    let D := relabel L (toLabelling ell) (C i)
    let k := maskSubset D u
    have B : bits k = 1 := by
      rw [show bits k = (atVertex D u).card from bits_card D u,show D = relabel L (toLabelling ell) (C i) from rfl,reindex_local,relabel,Finset.card_map,card1]
    obtain ⟨a,b,ab,ha,hb⟩ := two_flags k B
    obtain ⟨p,up,ep⟩ := TIR3.NetworkLocalChart.port_ends ell u a
    obtain ⟨r,ur,er⟩ := TIR3.NetworkLocalChart.port_ends ell u b
    have read (l : Fin 3) (hl : flag k l = 1) : active L u (ell.edge u l).val (C i) = 1 := by
      have HH := flag_active u e u w ell D l
      rw [show maskSubset D u = k from rfl,hl,active,show D = relabel L (toLabelling ell) (C i) from rfl,relabel_half] at HH
      simpa only [active,Nat.cast_one] using HH.symm
    have tight := TIR3.GlobalTightness.all_noneligible_tight L C z q s t st hq bc hne hopen
      hbal hz hcov hodd htight opt
    by_cases h : SplitEdge (Adjacent G) u p
    · have hn : ¬ SplitEdge (Adjacent G) u r := by
        intro hr
        obtain ⟨ell0,_,_,_,_⟩ := exists_bipolar_open_full st hq bc
        have eq := split_edge_matching (Adjacent G) (netSym (G := G)) (netIrr (G := G))
          (cubic_numbering (numbering ell0)) bc h hr
        rw [← eq] at er
        exact ab ((ell.edge u).injective (Subtype.ext (G.simple (ep.trans er.symm))))
      exact ⟨_,u,r,ur,er,tight _ _ _ er (.inr hn),read b hb⟩
    · exact ⟨_,u,p,up,ep,tight _ _ _ ep (.inr h),read a ha⟩

end TIR3.RemainingColumn

#print axioms TIR3.RemainingColumn.classify
