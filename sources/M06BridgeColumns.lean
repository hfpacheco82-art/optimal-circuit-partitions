import M05V70Synthesis
import M05V70Integrated
import M05V72Core

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core

namespace M06.Bridge

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

private theorem rebuild_low (m : Mask) (hm : lowMask m = true) :
    buildMask (flagAt m 0) (flagAt m 1) (flagAt m 2) = m := by
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;> (first | rfl | exact False.elim (Bool.noConfusion hm))

theorem tight_column_dichotomy (r : V → ℚ) (hr : ∀ v, 0 ≤ r v) (hb : geomBudget G r)
    (m : V → Mask) (hm : minimal L m) (ht : (∑ v, localPrice (r v) (m v)) = 1) :
    (∃ v, m = singleTrio v) ∨ (∃ e, m = synthesis L {e}) ∨
      ∃ S, eligible G S ∧ (∑ v ∈ S, r v) + ((cut G S).card:ℚ)/6 = 1 ∧
        m = synthesis L (inside G S) := by
  classical
  by_cases hn : (activeVertices m).Nonempty
  · have hf := active_inside L m hm.1
    have hc := active_connected_of_minimal L m hm
    have hd (v : V) (hv : v∈activeVertices m) : 0 < subdegree G (activeEdges L m) v := by
      rw [active_degree L m hm.1]
      simpa [activeVertices] using hv
    have hlo := tight_lowers L r hr hb m hm hn ht
    have hsyn : m = synthesis L (activeEdges L m) := by
      funext v
      by_cases hv : v ∈ activeVertices m
      · have hall (i : Fin 3) : L.port v i ∈ activeEdges L m ↔ flagAt (m v) i = true := by
          have hp : L.port v i ∈ ports G v := by
            rw [← L.onboard]; exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
          have hh : L.port v i ∈ activeEdges L m ↔ L.port v i ∈ activeEdges L m ∩ ports G v := by
            simp [hp]
          rw [hh,active_inter_eq L m hm.1,localActive]
          simp [L.port v |>.injective.eq_iff]
        have hf' (i : Fin 3) : decide (L.port v i ∈ activeEdges L m) = flagAt (m v) i := by
          cases hi : flagAt (m v) i <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,
            decide_false,decide_true]
        rw [synthesis, hf' 0,hf' 1,hf' 2,rebuild_low _ (hlo v hv)]
      · rw [outside_active_zero L m hm hn hv, synthesis_off L _ _ hf _ hv]
    have hp := support_price_le_column L r hr m hm
    rw [ht] at hp
    by_cases h : 2 < (activeVertices m).card
    · have hmin := tight_no_leaf_large G r hr hb _ _ hf hc h hd hp
      have hconn : cutConnected G (activeVertices m) (inside G (activeVertices m)) := by
        intro U hU hUne hne
        obtain ⟨e,he,hcross⟩ := hc U hU hUne hne
        exact ⟨e,hf he,hcross⟩
      have hm' : ∀ v∈activeVertices m, 2≤subdegree G (inside G (activeVertices m)) v :=
        fun v hv => (hmin v hv).trans (subdegree_mono G v hf)
      have hh := direct_budget_sufficient G r hr hb _ _ hf hn hc hd
      have heq : directSupportPrice G r (activeVertices m) (activeEdges L m)=1 := le_antisymm hp hh
      obtain ⟨hF,hB⟩ := (tight_pruned_iff G r _ _ hf hmin (hb _ hn hconn hm')).mp heq
      exact Or.inr (Or.inr ⟨_,⟨hn,hconn,hm'⟩,hB,hF ▸ hsyn⟩)
    · obtain ⟨v,hv⟩ := hn
      have Hv := subdegree_lt_component_card G (activeVertices m) (activeEdges L m) hf hv
      have hs : (activeVertices m).card = 2 := by have := hd v hv; omega
      obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < subdegree G (activeEdges L m) v from hd v hv)
      have he' := (Finset.mem_inter.mp he).1
      have hsingle : activeEdges L m = {e} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he')
        rw [Finset.card_singleton]
        have hcard := Finset.card_le_card hf
        have hi : (inside G (activeVertices m)).card ≤ 1 := by
          obtain ⟨a,b,hab,hAb⟩ := Finset.card_eq_two.mp hs
          have H (f : E) (hf' : f ∈ inside G (activeVertices m)) : G.ends f = activeVertices m :=
            Finset.eq_of_subset_of_card_le ((mem_inside_iff_endpoints G).mp hf') (by rw [G.loopless,hs])
          have heEq := H e (hf he')
          have hsub : inside G (activeVertices m) ⊆ {e} := by
            intro f hff
            exact Finset.mem_singleton.mpr (G.simple ( (H f hff).trans heEq.symm))
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
        omega
      exact Or.inr (Or.inl ⟨e,hsingle ▸ hsyn⟩)
  · obtain ⟨v,hv⟩ := hm.2.1
    have H : t (m v) = 0 := by
      by_cases h : t (m v) = 0
      · exact h
      · exact (hn ⟨v,by simp [activeVertices, show 0 < t (m v) by omega]⟩).elim
    exact Or.inl ⟨v,isolated_nonempty_forces_trio L m hm v hv H⟩

end M06.Bridge
