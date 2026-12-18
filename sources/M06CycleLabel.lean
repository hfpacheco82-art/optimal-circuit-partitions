import M06V73Order

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.CycleLabel
open M06.V73
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

theorem endpoints_in_ports (S : Finset V) (v w : V) (e : E)
    (he : G.ends e = {v,w}) (hv : v ∈ S) (hw : w ∈ S) : e ∈ inside G S ∩ ports G v :=
  port_in_inter G S v w e he hv hw

theorem flip_ends {e : E} {u v : V} (he : G.ends e = {u,v}) : G.ends e = {v,u} :=
  he.trans (Finset.pair_comm _ _)

theorem start (S : Finset V) (u : V) (hd : subdegree G (inside G S) u = 2) :
    ∃ v ∈ S, v ≠ u ∧ ∃ e, G.ends e = {u,v} := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [show (inside G S ∩ ports G u).card = 2 from hd]; decide)
  obtain ⟨v,hv,hev⟩ := port_ends G u e (Finset.mem_inter.mp he).2
  exact ⟨v,(mem_inside_iff_endpoints G).mp (Finset.mem_inter.mp he).1 (by simp [hev]),hv,e,hev⟩

theorem advance (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) (e : E)
    (he : G.ends e = {u,v}) (hd : subdegree G (inside G S) v = 2) :
    ∃ w ∈ S, w ≠ u ∧ w ≠ v ∧ ∃ f, G.ends f = {v,w} := by
  have he' := endpoints_in_ports G S v u e (flip_ends G he) hv hu
  have hh : ((inside G S ∩ ports G v).erase e).card = 1 := by
    rw [Finset.card_erase_of_mem he',show (inside G S ∩ ports G v).card = 2 from hd]
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp hh
  have hf' : f ∈ (inside G S ∩ ports G v).erase e := by simp [hf]
  obtain ⟨hfe,hfm⟩ := Finset.mem_erase.mp hf'
  obtain ⟨w,hw,hvw⟩ := port_ends G v f (Finset.mem_inter.mp hfm).2
  have hwu : w ≠ u := fun h => hfe (G.simple ((h ▸ hvw).trans (flip_ends G he).symm))
  exact ⟨w,(mem_inside_iff_endpoints G).mp (Finset.mem_inter.mp hfm).1 (by simp [hvw]),hwu,hw,f,hvw⟩

theorem closed_by_degree (S R : Finset V) (hR : R ⊆ S) (hRn : R.Nonempty)
    (hc : cutConnected G S (inside G S))
    (hdegS : ∀ v ∈ S, subdegree G (inside G S) v = 2)
    (hdegR : ∀ v ∈ R, 2 ≤ subdegree G (inside G R) v) : R = S := by
  classical
  by_contra hn
  obtain ⟨e,he,hcross⟩ := hc R hR hRn hn
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hcross
  have hm : v ∈ R ∩ G.ends e := by simp [hv]
  obtain ⟨hvR,hvE⟩ := Finset.mem_inter.mp hm
  have hsub : inside G R ∩ ports G v ⊆ inside G S ∩ ports G v := by
    intro f hf
    obtain ⟨hf,hp⟩ := Finset.mem_inter.mp hf
    exact Finset.mem_inter.mpr ⟨internal_mono G hR hf,hp⟩
  have hEq := Finset.eq_of_subset_of_card_le hsub
    (show subdegree G (inside G S) v ≤ subdegree G (inside G R) v by
      exact (hdegS v (hR hvR)).trans_le (hdegR v hvR))
  have hei : e ∈ inside G R ∩ ports G v := hEq.symm ▸
    (Finset.mem_inter.mpr ⟨he,(mem_ports G v e).mpr hvE⟩)
  exact M06.V73.cut_not_inside G R e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcross⟩)
    (Finset.mem_inter.mp hei).1

theorem degree_two_of_two_edges (R : Finset V) (u v w : V)
    (hu : u ∈ R) (hv : v ∈ R) (hw : w ∈ R) (hvw : v ≠ w)
    (e f : E) (he : G.ends e = {u,v}) (hf : G.ends f = {u,w}) :
    2 ≤ subdegree G (inside G R) u := by
  have hue : e ∈ inside G R ∩ ports G u := endpoints_in_ports G R u v e he hu hv
  have huf : f ∈ inside G R ∩ ports G u := endpoints_in_ports G R u w f hf hu hw
  have hne : e ≠ f := by
    intro hh
    subst f
    have huV : u ≠ v := by
      intro Eq
      have hh := G.loopless e
      rw [he,Eq] at hh
      simp at hh
    have H : v ∈ G.ends e := by simp [he]
    rw [hf] at H
    simpa [huV.symm,hvw] using H
  have H := Finset.card_le_card ((Finset.insert_subset_iff.mpr ⟨hue,Finset.singleton_subset_iff.mpr huf⟩) :
    ({e,f} : Finset E) ⊆ inside G R ∩ ports G u)
  rw [Finset.card_pair hne] at H
  exact H

theorem closed_triangle (S : Finset V) (a b c : V)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hco : cutConnected G S (inside G S)) (hd : ∀ v ∈ S, subdegree G (inside G S) v = 2)
    (e f g : E) (he : G.ends e = {a,b}) (hf : G.ends f = {b,c}) (hg : G.ends g = {c,a}) :
    S.card = 3 := by
  have hR : ({a,b,c} : Finset V) ⊆ S := by simp [Finset.insert_subset_iff,ha,hb,hc]
  have C := closed_by_degree G S {a,b,c} hR (by simp) hco hd
  have CE : ({a,b,c} : Finset V) = S := by
    apply C
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact degree_two_of_two_edges G _ _ b c (by simp) (by simp) (by simp) bc e g he (flip_ends G hg)
    · exact degree_two_of_two_edges G _ _ a c (by simp) (by simp) (by simp) ac e f (flip_ends G he) hf
    · exact degree_two_of_two_edges G _ _ a b (by simp) (by simp) (by simp) ab g f hg (flip_ends G hf)
  rw [← CE,Finset.card_insert_of_not_mem (by simp [ab,ac]),Finset.card_pair bc]

theorem closed_square (S : Finset V) (a b c d : V)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd' : d ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (hco : cutConnected G S (inside G S)) (hd : ∀ v ∈ S, subdegree G (inside G S) v = 2)
    (e f g h : E) (he : G.ends e = {a,b}) (hf : G.ends f = {b,c}) (hg : G.ends g = {c,d})
    (hh : G.ends h = {d,a}) : S.card = 4 := by
  have hR : ({a,b,c,d} : Finset V) ⊆ S := by simp [Finset.insert_subset_iff,ha,hb,hc,hd']
  have C := closed_by_degree G S {a,b,c,d} hR (by simp) hco hd
  have CE : ({a,b,c,d} : Finset V) = S := by
    apply C
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact degree_two_of_two_edges G _ _ b d (by simp) (by simp) (by simp) bd e h he (flip_ends G hh)
    · exact degree_two_of_two_edges G _ _ a c (by simp) (by simp) (by simp) ac e f (flip_ends G he) hf
    · exact degree_two_of_two_edges G _ _ b d (by simp) (by simp) (by simp) bd f g (flip_ends G hf) hg
    · exact degree_two_of_two_edges G _ _ c a (by simp) (by simp) (by simp) ac.symm g h (flip_ends G hg) hh
  rw [← CE,Finset.card_insert_of_not_mem (by simp [ab,ac,ad]),
    Finset.card_insert_of_not_mem (by simp [bc,bd]),Finset.card_pair cd]

#print axioms M06.CycleLabel.closed_triangle
#print axioms M06.CycleLabel.closed_square
end M06.CycleLabel
