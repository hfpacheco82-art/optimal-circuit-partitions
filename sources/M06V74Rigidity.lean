import M06V74ShortCycle

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
open M06.V73 (inside_inter)
namespace M06.V74
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

theorem endpoints_of_split (A : Finset V) (e : E)
    (hc : (A ∩ G.ends e).card = 1) :
    ∃ v u, v ∈ A ∧ v ∈ G.ends e ∧ u ∉ A ∧ u ∈ G.ends e := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ G.ends e).card)
  have he : (G.ends e \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun hh => by
    rw [Finset.inter_eq_right.mpr hh,G.loopless] at hc
    omega)
  obtain ⟨u,hu⟩ := he
  exact ⟨v,u,(Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2,
    (Finset.mem_sdiff.mp hu).2,(Finset.mem_sdiff.mp hu).1⟩

theorem interior_boundary_edge {S : Finset V} (hs : eligible G S) (notCycle : ¬ Cycle G S)
    (hp : S ≠ Finset.univ) (conn : cutConnected G Finset.univ (inside G Finset.univ)) :
    ∃ v ∈ S, ∃ u ∈ S, ∃ e ∈ inside G S, v ∈ G.ends e ∧ u ∈ G.ends e ∧
      subdegree G (inside G S) v = 2 ∧ subdegree G (inside G S) u = 3 := by
  classical
  let A := S.filter (fun v => subdegree G (inside G S) v = 2)
  have hA : A ⊆ S := Finset.filter_subset _ _
  have ha : A ≠ S := by
    intro h
    apply notCycle
    intro v hv
    exact (Finset.mem_filter.mp (h.symm ▸ hv : v ∈ A)).2
  obtain ⟨g,_,hg⟩ := conn S (Finset.subset_univ _) hs.1 hp
  have gcut : g ∈ cut G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
  have hc : 0 < (cut G S).card := Finset.card_pos.mpr ⟨g,gcut⟩
  have hd := boundary_as_degree_two G S hs
  have hne : A.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (degClass G S (inside G S) 2).card
    omega
  obtain ⟨e,he,hce⟩ := hs.2.1 A hA hne ha
  obtain ⟨v,u,hv,hve,hu,hue⟩ := endpoints_of_split G A e hce
  have hvS := hA hv
  have huS := (mem_inside_iff_endpoints G).mp he hue
  have hud : subdegree G (inside G S) u ≠ 2 := fun h =>
    hu (Finset.mem_filter.mpr ⟨huS,h⟩)
  have hm := hs.2.2 u huS
  have hx := subdegree_le_three G (inside G S) u
  exact ⟨v,hvS,u,huS,e,he,hve,hue,(Finset.mem_filter.mp hv).2,by omega⟩

theorem second_internal_port {S : Finset V} {v : V} {e : E}
    (hdeg : subdegree G (inside G S) v = 2) (he : e ∈ inside G S) (hev : v ∈ G.ends e) :
    ∃ f ∈ inside G S, f ≠ e ∧ v ∈ G.ends f := by
  have he' : e ∈ inside G S ∩ ports G v := Finset.mem_inter.mpr ⟨he,(mem_ports G v e).mpr hev⟩
  have hc := Finset.card_erase_add_one he'
  have hn : 0 < ((inside G S ∩ ports G v).erase e).card := by
    change (inside G S ∩ ports G v).card = 2 at hdeg
    omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hn
  obtain ⟨hfne,hf⟩ := Finset.mem_erase.mp hf
  exact ⟨f,(Finset.mem_inter.mp hf).1,hfne,(mem_ports G v f).mp (Finset.mem_inter.mp hf).2⟩

theorem crossing_forces_other_port {S R : Finset V} (hR : eligible G R)
    {v : V} (hv : v ∈ R) {e f : E} (hef : e ≠ f)
    (ei : e ∈ inside G S) (fi : f ∈ inside G S) (fc : f ∈ cut G R)
    (ev : v ∈ G.ends e) (fv : v ∈ G.ends f)
    (deg : subdegree G (inside G S) v = 2) :
    e ∈ inside G R ∧ subdegree G (inside G (S ∩ R)) v = 1 := by
  let A := inside G S ∩ ports G v
  let B := inside G R ∩ ports G v
  have fp : f ∈ ports G v := (mem_ports G v f).mpr fv
  have fno : f ∉ inside G R := by
    intro hh
    have hc := (Finset.mem_filter.mp hh).2
    have fc' := (Finset.mem_filter.mp fc).2
    omega
  have hB : B ⊆ (ports G v).erase f := fun j hj =>
    Finset.mem_erase.mpr ⟨fun h => fno (h ▸ (Finset.mem_inter.mp hj).1),(Finset.mem_inter.mp hj).2⟩
  have hge : 2 ≤ B.card := hR.2.2 _ hv
  have hP : (ports G v).card = 3 := G.cubic v
  have hBc : ((ports G v).erase f).card = 2 := by rw [Finset.card_erase_of_mem fp,hP]
  have hBeq := Finset.eq_of_subset_of_card_le hB (by omega)
  have heB : e ∈ B := hBeq.symm ▸
    Finset.mem_erase.mpr ⟨hef,(mem_ports G v e).mpr ev⟩
  have heR := (Finset.mem_inter.mp heB).1
  refine ⟨heR,?_⟩
  have hsub : inside G (S ∩ R) ∩ ports G v ⊆ A.erase f := by
    intro j hj
    rw [inside_inter] at hj
    obtain ⟨hh,hp⟩ := Finset.mem_inter.mp hj
    obtain ⟨hs,hr⟩ := Finset.mem_inter.mp hh
    exact Finset.mem_erase.mpr ⟨fun h => fno (h ▸ hr),Finset.mem_inter.mpr ⟨hs,hp⟩⟩
  have hupper := Finset.card_le_card hsub
  have hfA : f ∈ A := Finset.mem_inter.mpr ⟨fi,fp⟩
  have hA := Finset.card_erase_add_one hfA
  have hlow : 0 < subdegree G (inside G (S ∩ R)) v := by
    apply Finset.card_pos.mpr
    exact ⟨e,Finset.mem_inter.mpr ⟨by rw [inside_inter]; exact Finset.mem_inter.mpr ⟨ei,heR⟩,
      (mem_ports G v e).mpr ev⟩⟩
  change (inside G (S ∩ R) ∩ ports G v).card ≤ (A.erase f).card at hupper
  change A.card = 2 at deg
  change 0 < (inside G (S ∩ R) ∩ ports G v).card at hlow
  change (inside G (S ∩ R) ∩ ports G v).card = 1
  omega

/-- v74.1 at the existing v72 interface from tight columns to graph data.
The lack of a short saturated cycle eliminates every noncanonical datum. -/
theorem canonical_if_no_short_saturated {r : V → ℝ} (D : OptimalData G r)
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : 6 ≤ Fintype.card V) (conn : cutConnected G Finset.univ (inside G Finset.univ))
    (noShort : ¬ ∃ S, Saturated G r S ∧ Cycle G S ∧ (S.card = 4 ∨ S.card = 5)) :
    Canonical G D := by
  by_contra hcan
  have hneq : Fintype.card V ≠ 6 := fun h => hcan (canonical_six G D hr cap total budget h)
  obtain ⟨hTri,v0,_,hcover⟩ := noncanonical_obstruction G D hr cap total budget (by omega) hcan
  have satSome : ∃ S, Saturated G r S := by
    obtain ⟨S,hm,hp,_,_,_⟩ := hcover v0 0
    exact ⟨S,hp,D.sat S hm hp⟩
  obtain ⟨S,hS⟩ := maximal_exists G r satSome
  have noCycle : ¬ Cycle G S := fun h =>
    noShort ⟨S,hS.1,h,cycle_short_of_saturated G hr hS.1 h hTri⟩
  obtain ⟨v,hv,u,hu,e,he,ev,eu,vd,ud⟩ :=
    interior_boundary_edge G hS.1.2.1 noCycle hS.1.1 conn
  obtain ⟨f,hfi,hfe,hfv⟩ := second_internal_port G vd he ev
  obtain ⟨i,hi⟩ := D.ontoPort v f ((mem_ports G v f).mpr hfv)
  obtain ⟨R,Rm,Rp,_,vR,Rc⟩ := hcover v i
  have hR : Saturated G r R := ⟨Rp,D.sat R Rm Rp⟩
  obtain ⟨eR,ideg⟩ := crossing_forces_other_port G hR.2.1 vR hfe.symm he hfi (hi ▸ Rc) ev hfv vd
  have uR := (mem_inside_iff_endpoints G).mp eR eu
  have hcyc := maximal_crossing_through_interior_is_cycle G hr cap total budget hS hR
    (Finset.mem_inter.mpr ⟨hv,vR⟩) ideg (Finset.mem_inter.mpr ⟨hu,uR⟩) ud
  exact noShort ⟨R,hR,hcyc,cycle_short_of_saturated G hr hR hcyc hTri⟩

end M06.V74
