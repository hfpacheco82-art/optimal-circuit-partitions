import TIR3ZeroPriceGraph
import TIR3ExactLocalPieces

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.V87.STOrder
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.DoubleCharge

namespace TIR3.ActivePhysicalGraph
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

noncomputable def A (L : Labelling G) (D : Finset (V × Fin 4)) (x y : V) : Prop :=
  ∃ e, x ≠ y ∧ G.ends e = {x,y} ∧ active L x e D = 1 ∧ active L y e D = 1

theorem survives_deletion (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (hne : ∀ i, (C i).Nonempty)
    (closed : ∀ i f, ∑ p ∈ C i, signature L p f = 0)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v f, f ∈ ports G v → 1 ≤ mass L C z v f)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1)
    (bc : Biconn (Adjacent G)) (i : I) (hi : 0 < z i)
    (e : E) (s t : V) (st : s ≠ t) (he : G.ends e = {s,t})
    (htight : mass L C z s e = 1) (ha : active L s e (C i) = 1) (d : V) :
    Conn (A L (C i)) (fun v => (atVertex (C i) v).Nonempty ∧ v ≠ d) := by
  classical
  obtain ⟨r,R⟩ := TIR2.V87.STOrder.exists_st_order G bc (show Adjacent G s t from ⟨st,e,he⟩)
  obtain ⟨ell,o,Hr,hl,hr⟩ := exists_labels_of_st_full G st he R
  let L' := toLabelling ell
  let D := relabel L L' (C i)
  let m := maskSubset D
  have act (v : V) (j : Fin 3) : (flag (m v) j : ℝ) = active L v (ell.edge v j).val (C i) := by
    dsimp only [m]
    rw [flag_active v e s t ell,active,show D = relabel L L' (C i) from rfl,relabel_half]
    rfl
  have hEq := TIR3.ExactLocalPieces.same_half L (C i) s t e st he (closed i e)
  have ht : active L t e (C i) = 1 := by
    unfold active at ha ⊢
    rw [hEq] at ha
    exact ha
  have lflag : flag (m s) 0 = 1 := by
    have H := act s 0
    rw [ell.port_left,ha] at H
    exact_mod_cast H
  have rflag : flag (m t) 0 = 1 := by
    have H := act t 0
    rw [ell.port_right,ht] at H
    exact_mod_cast H
  have hcost := (TIR3.PhysicalTightness.transport_physical L C z e s t st he ell o hl hr
    hne closed hz hcov hodd htight opt).2 i hi
  change (∑ v, (price (m v) : ℝ)) = _ at hcost
  rw [ha] at hcost
  have zcost (v : V) : price (m v) = 0 := by
    have H := Finset.single_le_sum (s := Finset.univ) (f := fun w => (price (m w) : ℝ))
      (fun w _ => Nat.cast_nonneg _) (Finset.mem_univ v)
    change (price (m v) : ℝ) ≤ ∑ w, (price (m w) : ℝ) at H
    rw [hcost] at H
    have hh : (price (m v) : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (price (m v))]
    exact_mod_cast hh
  have coh : TIR2.V87.coherent (B := incidence ell st he) m :=
    coherent_mask_of_open ell st he D (fun f => (relabel_closed L L' (C i) f.val).trans (closed i f.val))
  have lo (v : V) : o.rank s ≤ o.rank v := by
    rw [Hr]
    by_cases h : v = s
    · simp [h]
    · exact (R.first v (Finset.mem_univ _) h).le
  have high (v : V) : o.rank v ≤ o.rank t := by
    rw [Hr]
    by_cases h : v = t
    · simp [h]
    · exact (R.last v (Finset.mem_univ _) h).le
  have connected := TIR3.ZeroPriceGraph.connected_after_delete (incidence ell st he) o m
    coh zcost lflag rflag hl hr lo high d
  have support (v : V) : m v ≠ 0 ↔ (atVertex (C i) v).Nonempty := by
    have B : ∀ k : Fin 16, k ≠ 0 ↔ 0 < (∑ j : Fin 4, bit k j.val) := by decide
    rw [B,bits_card,show D = relabel L L' (C i) from rfl,reindex_local,relabel,Finset.card_map,Finset.card_pos]
  have sub {u v : V} (h : TIR3.ZeroPriceGraph.joined (incidence ell st he) m u v) : A L (C i) u v := by
    rcases h with ⟨j,k,hm,hj,hk⟩|⟨hs,ht'⟩|⟨ht',hs⟩
    · change u ≠ v ∧ (ell.edge u j).val = (ell.edge v k).val ∧ (ell.edge u j).val ≠ e at hm
      obtain ⟨uv,ej,_⟩ := hm
      have hu := (mem_ports G u _).mp (ell.edge u j).property
      have hv := (mem_ports G v _).mp (ell.edge v k).property
      have en : G.ends (ell.edge u j).val = {u,v} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr (ej ▸ hv)⟩
        · simp [G.loopless,uv]
      have hA := (act u j).symm
      have hB := (act v k).symm
      rw [hj,Nat.cast_one] at hA
      rw [hk,Nat.cast_one,← ej] at hB
      exact ⟨_,uv,en,hA,hB⟩
    · change u = s at hs
      change v = t at ht'
      subst u; subst v
      exact ⟨e,st,he,ha,ht⟩
    · change u = t at ht'
      change v = s at hs
      subst u; subst v
      exact ⟨e,st.symm,he.trans (Finset.pair_comm _ _),ht,ha⟩
  intro u v hu hv
  have P := connected u v ⟨(support u).mpr hu.1,hu.2⟩ ⟨(support v).mpr hv.1,hv.2⟩
  induction P with
  | refl => exact .refl
  | tail _ h ih => exact (ih ⟨(support _).mp h.1.1,h.1.2⟩).tail ⟨⟨(support _).mp h.1.1,h.1.2⟩,
      ⟨(support _).mp h.2.1.1,h.2.1.2⟩,sub h.2.2⟩

end TIR3.ActivePhysicalGraph
#print axioms TIR3.ActivePhysicalGraph.survives_deletion
