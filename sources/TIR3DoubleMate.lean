import TIR3DoubleCharge

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.LocalSupport

namespace TIR3.DoubleMate

instance (a b c k : Fin 16) : Decidable (types a b c k) := by unfold types; infer_instance
private theorem left_type : ∀ k : Fin 16, types 1 2 12 k →
    flag k 0 = 0 → flag k 1 = 0 → k = 0 ∨ k = 7 ∨ k = 12 := by decide

private theorem right_type : ∀ k : Fin 16, types 1 4 10 k →
    flag k 0 = 0 → flag k 2 = 0 → k = 0 ∨ k = 7 ∨ k = 10 := by decide

private theorem noflag : ∀ k : Fin 16, (k = 0 ∨ k = 7) → ∀ j : Fin 3, flag k j = 0 := by decide

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}

/-- A positive column meeting a double at one vertex can only be empty,
a trio, or a double at every vertex, in physical coordinates. -/
theorem local_without_tight (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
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
    (i : I) (hi : 0 < z i) (v : V)
    (hd : (v,3) ∈ C i ∧ (TIR3.DoubleCharge.atVertex (C i) v).card = 2)
    (u : V) :
    ∃ (e : E) (w : V) (ell : Labels G u w e),
      let k := maskSubset (relabel L (toLabelling ell) (C i)) u
      (k = 0 ∨ k = 7 ∨ k = 10 ∨ k = 12) ∧
      (∀ j : Fin 3, active L u (ell.edge u j).val (C i) ≠ 0 →
        (u,3) ∈ C i ∧ (TIR3.DoubleCharge.atVertex (C i) u).card = 2) := by
  classical
  have closed (p : I) := TIR3.OpeningTransport.close_column L q s t st hq (C p) (hopen p) (hbal p)
  obtain ⟨e,w,ell,ht0,ht,_,hl,hr⟩ :=
    TIR3.NetworkLocalChart.network_chart L C z q s t st hq bc hne hopen hbal hz hcov hodd htight opt u
  let k := maskSubset (relabel L (toLabelling ell) (C i)) u
  have read (j : Fin 3) : (flag k j : ℝ) = active L u (ell.edge u j).val (C i) := by
    dsimp only [k]
    rw [flag_active u e u w ell,active,relabel_half]
    rfl
  have zero (j : Fin 3) (hj : mass L C z u (ell.edge u j).val = 1) :
      flag k j = 0 := by
    obtain ⟨u',hn,he⟩ := TIR3.NetworkLocalChart.port_ends ell u j
    have H := TIR3.DoubleCharge.no_tight_edge L C z hne closed hz hcov
      ((reduced_incidence_iff L C z).mp hodd) opt bc i hi v hd _ u u' hn he hj
    exact_mod_cast (read j).trans H
  have shapes : k = 0 ∨ k = 7 ∨ k = 10 ∨ k = 12 := by
    rcases ht with h|h
    · obtain ⟨_,_,_,_,_,_,_,_,H⟩ := hl h
      rcases left_type k (H i hi) (zero 0 ht0) (zero 1 h) with h0|h7|h12
      · exact .inl h0
      · exact .inr (.inl h7)
      · exact .inr (.inr (.inr h12))
    · obtain ⟨_,_,_,_,_,_,_,_,H⟩ := hr h
      rcases right_type k (H i hi) (zero 0 ht0) (zero 2 h) with h0|h7|h10
      · exact .inl h0
      · exact .inr (.inl h7)
      · exact .inr (.inr (.inl h10))
  refine ⟨e,w,ell,shapes,fun j hj => ?_⟩
  have K : k = 10 ∨ k = 12 := by
    rcases shapes with a|a|a
    · exact (hj (by rw [← read, noflag k (.inl a) j]; norm_num)).elim
    · exact (hj (by rw [← read, noflag k (.inr a) j]; norm_num)).elim
    · exact a
  obtain ⟨hm,hc⟩ := (TIR3.DoubleCharge.double_iff_physical
    (relabel L (toLabelling ell) (C i)) u).mp (.inr K)
  rw [TIR3.DoubleCharge.reindex_local, relabel, Finset.card_map] at hc
  exact ⟨(TIR3.DoubleCharge.reindex_star _ _ _ _).mp hm,hc⟩

end TIR3.DoubleMate

#print axioms TIR3.DoubleMate.local_without_tight
