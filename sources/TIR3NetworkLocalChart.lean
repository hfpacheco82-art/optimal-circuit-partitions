import TIR3LocalSupport
import TIR3GlobalTightness

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.LocalMassBridge TIR3.LocalSupport

namespace TIR3.NetworkLocalChart
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}

theorem port_ends {a b : V} {e : E} (ell : Labels G a b e) (u : V) (j : Fin 3) :
    ∃ w, u ≠ w ∧ G.ends (ell.edge u j).val = {u,w} := by
  let f := (ell.edge u j).val
  have hu : u ∈ G.ends f := (mem_ports G u f).mp (ell.edge u j).property
  have card := Finset.card_erase_of_mem hu
  rw [G.loopless] at card
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.ends f).erase u).card)
  obtain ⟨hn,hw⟩ := Finset.mem_erase.mp hw
  refine ⟨w,hn.symm,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hw⟩
  · simp [G.loopless,hn.symm]

theorem some_majority_tight {a b : V} {e : E} (ell : Labels G a b e) (u : V)
    (cub : Cubic (Adjacent G)) (bc : Biconn (Adjacent G))
    (P : E → Prop)
    (ht : ∀ (f : E) (w : V), G.ends f = {u,w} →
      ¬ SplitEdge (Adjacent G) u w → P f) :
    P (ell.edge u 1).val ∨ P (ell.edge u 2).val := by
  obtain ⟨v,_,ev⟩ := port_ends ell u 1
  obtain ⟨w,_,ew⟩ := port_ends ell u 2
  classical
  by_cases hv : SplitEdge (Adjacent G) u v
  · right
    apply ht _ w ew
    intro hw
    have eq := split_edge_matching (Adjacent G) (netSym (G := G)) (netIrr (G := G)) cub bc hv hw
    rw [← eq] at ew
    have E := (ell.edge u).injective (Subtype.ext (G.simple (ev.trans ew.symm)))
    exact (by decide : (1 : Fin 3) ≠ 2) E
  · exact Or.inl (ht _ _ ev hv)

/-- Physical local form of every fractional balanced optimum. The auxiliary
numbering may depend on the vertex; both possible majority-port orders are
allowed. Bucket weights refer to the actual reindexed columns. -/
theorem network_chart (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q : E) (s t : V) (st : s ≠ t)
    (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (hne : ∀ i, (C i).Nonempty)
    (hopen : ∀ i f, ∑ p ∈ C i, openSig L q p f = 0)
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s q = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1) (u : V) :
    ∃ (e : E) (w : V) (ell : Labels G u w e),
      let m := fun i => maskSubset (relabel L (toLabelling ell) (C i)) u
      let F := fun j : Fin 3 => mass L C z u (ell.edge u j).val
      let b := bucket m z
      F 0 = 1 ∧ (F 1 = 1 ∨ F 2 = 1) ∧
      ((F 1 = 1 ∧ F 2 = 1) → b 7 = 1 ∧ b 8 = 1 ∧
        ∀ i, 0 < z i → m i = 0 ∨ m i = 7 ∨ m i = 8) ∧
      (F 1 = 1 → ∃ x ∈ Set.Icc (0 : ℝ) 1, x = (F 2 - 1) / 2 ∧
          b 1 = x ∧ b 2 = x ∧ b 7 = 1 - x ∧ b 8 = 1 - x ∧ b 12 = x ∧
          (∀ i, 0 < z i → types 1 2 12 (m i))) ∧
      (F 2 = 1 → ∃ x ∈ Set.Icc (0 : ℝ) 1, x = (F 1 - 1) / 2 ∧
          b 1 = x ∧ b 4 = x ∧ b 7 = 1 - x ∧ b 8 = 1 - x ∧ b 10 = x ∧
          (∀ i, 0 < z i → types 1 4 10 (m i))) := by
  classical
  have tight := TIR3.GlobalTightness.all_noneligible_tight L C z q s t st hq bc hne hopen
    hbal hz hcov hodd htight opt
  obtain ⟨ell0,_,_,_,_⟩ := exists_bipolar_open_full st hq bc
  have cub := cubic_numbering (numbering ell0)
  have pick := some_majority_tight ell0 u cub bc (fun f => mass L C z u f = 1)
    (fun f w hf hns => tight f u w hf (.inr hns))
  have pick' : ∃ j : Fin 3, mass L C z u (ell0.edge u j).val = 1 :=
    pick.elim (fun h => ⟨1,h⟩) (fun h => ⟨2,h⟩)
  obtain ⟨j,hj⟩ := pick'
  obtain ⟨w,uw,he⟩ := port_ends ell0 u j
  let e := (ell0.edge u j).val
  obtain ⟨ell,_,_,_,ht,hs⟩ :=
    TIR3.OpeningTransport.arbitrary_tight_edge L C z q e s t u w st uw hq he bc
      hne hopen hbal hz hcov hodd hj opt
  let m := fun i => maskSubset (relabel L (toLabelling ell) (C i)) u
  have cov (k : Fin 4) : (∑ i, z i * (bit (m i) k.val : ℝ)) = 1 := by
    simpa only [m,bit_maskSubset,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
      relabel_coverage L (toLabelling ell) C z hcov (u,k)
  have read (k : Fin 3) : (∑ i, z i * (flag (m i) k : ℝ)) =
      mass L C z u (ell.edge u k).val := by
    dsimp only [m]
    simp_rw [flag_active u e u w ell, ← relabel_mass L (toLabelling ell) C z]
    rfl
  have H := chart m z hz hs cov ((read 0).trans (ht u))
  dsimp only at H
  rw [read 1, read 2] at H
  exact ⟨e,w,ell, ht u,
    some_majority_tight ell u cub bc _ (fun f a hf hns => tight f u a hf (.inr hns)), H⟩

end TIR3.NetworkLocalChart

#print axioms TIR3.NetworkLocalChart.port_ends
#print axioms TIR3.NetworkLocalChart.some_majority_tight
#print axioms TIR3.NetworkLocalChart.network_chart
