import M06V76Network
import M06V74Rigidity

open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06V76

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- At a covered edge the second ports of two distinct face cycles are different,
provided every overlap containing the edge is exactly its endpoints. -/
theorem second_ports_distinct (G : Network V E)
    {S T : Finset V} {e f : E}
    (inter : S ∩ T = G.ends e) (hfne : f ≠ e)
    (hS : f ∈ inside G S) (hT : f ∈ inside G T) : False := by
  have hf : G.ends f ⊆ G.ends e := by
    rw [← inter]
    exact Finset.subset_inter ((mem_inside_iff_endpoints G).mp hS)
      ((mem_inside_iff_endpoints G).mp hT)
  have he := Finset.eq_of_subset_of_card_le hf (by rw [G.loopless,G.loopless])
  exact hfne (G.simple he)

theorem covered_vertex_ports (G : Network V E)
    (F : Finset (Finset V)) (cyc : ∀ S∈F, M06.V74.Cycle G S)
    (overlap : ∀ S∈F, ∀ T∈F, S ≠ T → ∀ e∈inside G S, e∈inside G T → S ∩ T = G.ends e)
    (second : ∀ S∈F, ∀ e∈inside G S, ∃ T∈F, T ≠ S ∧ e ∈ inside G T)
    {v : V} {S : Finset V} (hS : S ∈ F) (hv : v ∈ S) :
    ∀ e∈ports G v, ∃ U∈F, e ∈ inside G U := by
  have hdeg := cyc S hS v hv
  obtain ⟨e,he⟩ : (inside G S ∩ ports G v).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < subdegree G (inside G S) v
    rw [hdeg]; decide
  obtain ⟨heS,hev'⟩ := Finset.mem_inter.mp he
  have hev := (mem_ports G v e).mp hev'
  obtain ⟨T,hT,hne,heT⟩ := second S hS e heS
  have hvT := (mem_inside_iff_endpoints G).mp heT hev
  obtain ⟨f,hf,hfe,hfv⟩ := M06.V74.second_internal_port G hdeg heS hev
  obtain ⟨j,hj,hje,hjv⟩ := M06.V74.second_internal_port G (cyc T hT v hvT) heT hev
  have hfj : f ≠ j := by
    intro h
    exact second_ports_distinct G (overlap S hS T hT hne.symm e heS heT) hfe hf (h ▸ hj)
  have hp : ({e,f,j}:Finset E) = ports G v := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hev',mem_ports,hfv,hjv]
    · rw [show (ports G v).card = 3 from G.cubic v]
      simp [hfe.symm,hje.symm,hfj]
  intro k hk
  rw [← hp] at hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · exact ⟨S,hS,heS⟩
  · exact ⟨S,hS,hf⟩
  · exact ⟨T,hT,hj⟩

theorem network_has_exact_two_cover (G : Network V E)
    (conn : cutConnected G Finset.univ Finset.univ)
    (F : Finset (Finset V)) (Fn : F.Nonempty) (nonempty : ∀ S∈F, S.Nonempty)
    (cyc : ∀ S∈F, M06.V74.Cycle G S)
    (overlap : ∀ S∈F, ∀ T∈F, S ≠ T → ∀ e∈inside G S, e∈inside G T → S ∩ T = G.ends e)
    (second : ∀ S∈F, ∀ e∈inside G S, ∃ T∈F, T ≠ S ∧ e ∈ inside G T) :
    ∀ e, ∃ p q : {S // S ∈ F}, p ≠ q ∧
      ∀ S : {S // S ∈ F}, e ∈ inside G S.val ↔ S = p ∨ S = q := by
  classical
  obtain ⟨src,dst,h⟩ := endpoints_of_network G
  let U := F.biUnion id
  have Ucover (v : V) (hv : v ∈ U) :
      ∀ e∈ports G v, ∃ T∈F, e ∈ inside G T := by
    obtain ⟨S,hS,hvS⟩ := Finset.mem_biUnion.mp hv
    exact covered_vertex_ports G F cyc overlap second hS hvS
  have Uwhole : U = Finset.univ := by
    by_contra hn
    obtain ⟨S,hS⟩ := Fn
    obtain ⟨v,hv⟩ := nonempty S hS
    have hu : U.Nonempty := ⟨v,Finset.mem_biUnion.mpr ⟨S,hS,hv⟩⟩
    obtain ⟨e,_,he⟩ := conn U (Finset.subset_univ U) hu hn
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [he]; decide : 0 < (U ∩ G.ends e).card)
    obtain ⟨hxU,hxe⟩ := Finset.mem_inter.mp hx
    obtain ⟨T,hT,heT⟩ := Ucover x hxU e ((mem_ports G x e).mpr hxe)
    have hsub : G.ends e ⊆ U := by
      intro y hy
      exact Finset.mem_biUnion.mpr ⟨T,hT,(mem_inside_iff_endpoints G).mp heT hy⟩
    rw [Finset.inter_eq_right.mpr hsub, G.loopless] at he
    omega
  intro e
  have hsrc : src e ∈ G.ends e := by simp [(h e).2]
  obtain ⟨S,hS,heS⟩ := Ucover (src e) (by rw [Uwhole]; exact Finset.mem_univ _)
    e ((mem_ports G (src e) e).mpr hsrc)
  obtain ⟨T,hT,hne,heT⟩ := second S hS e heS
  refine ⟨⟨S,hS⟩,⟨T,hT⟩,fun h => hne (congrArg Subtype.val h).symm,?_⟩
  intro W
  constructor
  · intro heW
    by_cases hWS : W.val = S
    · exact Or.inl (Subtype.ext hWS)
    by_cases hWT : W.val = T
    · exact Or.inr (Subtype.ext hWT)
    have hp (A : Finset V) (hA : A ∈ F) (heA : e ∈ inside G A) :=
      M06.V74.second_internal_port G (cyc A hA (src e) ((mem_inside_iff_endpoints G).mp heA hsrc)) heA hsrc
    obtain ⟨f,hf,hfe,hfv⟩ := hp S hS heS
    obtain ⟨j,hj,hje,hjv⟩ := hp T hT heT
    obtain ⟨k,hk,hke,hkv⟩ := hp W.val W.property heW
    have different {A B : Finset V} (ha : A∈F) (hb : B∈F) (ab : A≠B)
        (hea : e∈inside G A) (heb : e∈inside G B) {x y : E}
        (hx : x∈inside G A) (hy : y∈inside G B) (hxe : x≠e) : x≠y := by
      intro eq
      exact second_ports_distinct G (overlap A ha B hb ab e hea heb) hxe hx (eq ▸ hy)
    have fj := different hS hT hne.symm heS heT hf hj hfe
    have fk := different hS W.property (fun h => hWS h.symm) heS heW hf hk hfe
    have jk := different hT W.property (fun h => hWT h.symm) heT heW hj hk hje
    have hs : ({e,f,j,k}:Finset E) ⊆ ports G (src e) := by
      simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_ports,hsrc,hfv,hjv,hkv]
    have hc := Finset.card_le_card hs
    rw [show (ports G (src e)).card = 3 from G.cubic (src e)] at hc
    simp [hfe.symm,hje.symm,hke.symm,fj,fk,jk] at hc
  · rintro (rfl|rfl)
    · exact heS
    · exact heT

/-- Global cycle-only contradiction from the two geometric consequences of a
zero-triple fiber: pair overlaps and a second crossing for every present edge. -/
theorem network_pentagon_crossings_impossible (G : Network V E)
    (conn : cutConnected G Finset.univ Finset.univ)
    (r : V → ℝ) (total : ∑ v,r v = 1) (F : Finset (Finset V)) (Fn : F.Nonempty)
    (sat : ∀ S∈F, M06.V74.Saturated G r S)
    (cyc : ∀ S∈F, M06.V74.Cycle G S)
    (five : ∀ S∈F, S.card = 5)
    (overlap : ∀ S∈F, ∀ T∈F, S ≠ T → ∀ e∈inside G S, e∈inside G T → S ∩ T = G.ends e)
    (second : ∀ S∈F, ∀ e∈inside G S, ∃ T∈F, T ≠ S ∧ e ∈ inside G T) :
    False :=
  network_pentagon_cover_impossible G conn r total F Fn sat cyc five
    (network_has_exact_two_cover G conn F Fn (fun S h => (sat S h).2.1.1) cyc overlap second)

#print axioms second_ports_distinct
#print axioms covered_vertex_ports
#print axioms network_has_exact_two_cover
#print axioms network_pentagon_crossings_impossible
end M06V76
