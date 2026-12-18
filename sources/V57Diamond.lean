import V57Boundary

open scoped BigOperators

namespace TIR2.V57.Geometry

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem inside_iff_ends {S : Finset V} {e : E} : e ∈ inside G S ↔ G.ends e ⊆ S := by
  simp only [inside,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro H
    have H' : S ∩ G.ends e = G.ends e :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [G.loopless,H])
    rw [← H']
    exact Finset.inter_subset_left
  · intro H
    rw [Finset.inter_eq_right.mpr H,G.loopless]

theorem four_vertices_five_edges_diamond (S : Finset V)
    (hS : S.card = 4) (hI : (inside G S).card = 5) : HasDiamond G := by
  let I := (inside G S).image G.ends
  let P := S.powersetCard 2
  have IP : I ⊆ P := by
    intro J hJ
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hJ
    exact Finset.mem_powersetCard.mpr ⟨(inside_iff_ends G).mp he,G.loopless e⟩
  have PI : I.card = 5 := (Finset.card_image_of_injective _ G.simple).trans hI
  have PP : P.card = 6 := by simp [P,Finset.card_powersetCard,hS] <;> decide
  have PX : (P\I).card = 1 := by rw [Finset.card_sdiff IP,PP,PI]
  obtain ⟨M,hM⟩ := Finset.card_eq_one.mp PX
  have hm : M ∈ P\I := by rw [hM]; simp
  obtain ⟨hmP,hmI⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨hMS,hM2⟩ := Finset.mem_powersetCard.mp hmP
  obtain ⟨c,d,hcd,hce⟩ := Finset.card_eq_two.mp hM2
  have hres : (S\M).card = 2 := by rw [Finset.card_sdiff hMS,hS,hM2]
  obtain ⟨a,b,hab,hab'⟩ := Finset.card_eq_two.mp hres
  have ha : a ∈ S\M := by rw [hab']; simp
  have hb : b ∈ S\M := by rw [hab']; simp
  obtain ⟨haS,haM⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbS,hbM⟩ := Finset.mem_sdiff.mp hb
  have hcM : c ∈ M := by rw [hce]; simp
  have hdM : d ∈ M := by rw [hce]; simp
  have present {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hn : x ∉ M) :
      Incident G x y := by
    let J : Finset V := {x,y}
    have hJP : J ∈ P := by
      exact Finset.mem_powersetCard.mpr ⟨by simpa [J,Finset.insert_subset_iff] using And.intro hx hy,
        by simp [J,hne]⟩
    have hJI : J ∈ I := Classical.byContradiction fun ht => by
      have hh : J ∈ P \ I := Finset.mem_sdiff.mpr ⟨hJP,ht⟩
      rw [hM,Finset.mem_singleton] at hh
      exact hn (hh ▸ Finset.mem_insert_self _ _)
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp hJI
    exact ⟨e,by simp [he,J],by simp [he,J]⟩
  have hac : a ≠ c := fun h => haM (h ▸ hcM)
  have had : a ≠ d := fun h => haM (h ▸ hdM)
  have hbc : b ≠ c := fun h => hbM (h ▸ hcM)
  have hbd : b ≠ d := fun h => hbM (h ▸ hdM)
  exact ⟨a,b,c,d,hab,hcd,hac.symm,hbc.symm,had.symm,hbd.symm,
    present haS hbS hab haM,present haS (hMS hcM) hac haM,present haS (hMS hdM) had haM,
    present hbS (hMS hcM) hbc hbM,present hbS (hMS hdM) hbd hbM⟩

theorem four_stars_one_corner_forces_diamond (S : Finset V)
    (hS : S.card = 4) (v : V) (A : Finset E)
    (hA : Corner (toCubicPorts G) v A) (hx : cut G S = A) :
    HasDiamond G := by
  apply four_vertices_five_edges_diamond G S hS
  apply four_star_boundary_count G S hS
  exact hx ▸ hA.1

theorem diamond_from_noncanonical (a b : V) (h : Diamond (toCubicPorts G) a b)
    (hne : a ≠ b) : HasDiamond G := by
  obtain ⟨x,y,hxy,hxa,hxb,hya,hyb,hab,hx1,hx2,hy1,hy2⟩ := h
  have asIncident {x y : V} (h : Adj (toCubicPorts G) x y) : Incident G x y :=
    h.elim fun e he => ⟨e,(mem_ports G x e).mp he.1,(mem_ports G y e).mp he.2⟩
  have sym {x y : V} (h : Incident G x y) : Incident G y x :=
    h.elim fun e he => ⟨e,he.2,he.1⟩
  exact ⟨a,b,x,y,hne,hxy,hxa,hxb,hya,hyb,asIncident hab,sym (asIncident hx1),
    sym (asIncident hy1),sym (asIncident hx2),sym (asIncident hy2)⟩

end TIR2.V57.Geometry

#print axioms TIR2.V57.Geometry.four_vertices_five_edges_diamond
#print axioms TIR2.V57.Geometry.four_stars_one_corner_forces_diamond
#print axioms TIR2.V57.Geometry.diamond_from_noncanonical
