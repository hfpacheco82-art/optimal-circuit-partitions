import M07V81TriangleGraph
import M05V72Core

namespace TIR2.V81.Triangle
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.Amigo04.Topology M05.Core
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : Network V E} (L : Labelling H)

theorem one_end_cut {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (G : Network X Y) (F : Finset X) (e : Y)
    {x y : X} (hx : x ∈ G.ends e) (hy : y ∈ G.ends e) (hxF : x∈F) (hyF : y∉F) :
    (F ∩ G.ends e).card = 1 := by
  have two : G.ends e = {x,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hx,by simpa using hy⟩)
    have hxy : x ≠ y := by intro he; subst y; contradiction
    rw [G.loopless,Finset.card_pair hxy]
  rw [two]
  have hs : F ∩ ({x,y} : Finset X) = {x} := by
    ext z
    simp [Finset.mem_insert,Finset.mem_singleton]
    aesop
  simp [hs]

theorem tr_connected (hconn : cutConnected H Finset.univ Finset.univ) :
    cutConnected (Tr L) Finset.univ Finset.univ := by
  intro F _ hF hproper
  by_cases hs : ∃ (v : V) (i j : Fin 3), (v,i) ∈ F ∧ (v,j) ∉ F
  · obtain ⟨v,i,j,hI,hJ⟩ := hs
    have hij : i ≠ j := by intro he; subst j; contradiction
    have hthird : ∃ p : Fin 3, i ≠ p ∧ j ≠ p := by
      fin_cases i <;> fin_cases j <;> simp_all <;> decide
    obtain ⟨p,hp,hq⟩ := hthird
    exact ⟨Sum.inl (v,p),Finset.mem_univ _,
      one_end_cut (Tr L) F _ ((in_trEnds_internal L v v i p).2 ⟨rfl,hp⟩)
        ((in_trEnds_internal L v v j p).2 ⟨rfl,hq⟩) hI hJ⟩
  have uniform (v : V) (i j : Fin 3) : (v,i) ∈ F ↔ (v,j) ∈ F := by
    constructor
    · intro hi
      by_contra hj
      exact hs ⟨v,i,j,hi,hj⟩
    · intro hj
      by_contra hi
      exact hs ⟨v,j,i,hj,hi⟩
  let S : Finset V := Finset.univ.filter (fun v => (v,0) ∈ F)
  have fS (v : V) (j : Fin 3) : v ∈ S ↔ (v,j) ∈ F := by
    simpa [S] using uniform v 0 j
  have hS : S.Nonempty := by
    obtain ⟨⟨v,j⟩,hj⟩ := hF
    exact ⟨v,(fS v j).2 hj⟩
  have hSU : S ≠ Finset.univ := by
    intro he
    apply hproper
    apply Finset.eq_univ_of_forall
    rintro ⟨v,j⟩
    exact (fS v j).mp (he.symm ▸ Finset.mem_univ v)
  obtain ⟨e,_,he⟩ := hconn S (Finset.subset_univ _) hS hSU
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp he
  have hx' : x ∈ S ∩ H.ends e := by simp [hx]
  have hErase : ((H.ends e).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hx').2,H.loopless]
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hErase
  have hy' : y ≠ x ∧ y ∈ H.ends e := Finset.mem_erase.mp (by simp [hy])
  have hyS : y ∉ S := by
    intro hh
    have hh' : y ∈ S ∩ H.ends e := Finset.mem_inter.mpr ⟨hh,hy'.2⟩
    exact hy'.1 (by simpa [hx] using hh')
  have hex : (x,extIndex L x e) ∈ (Tr L).ends (Sum.inr e) :=
    Finset.mem_map.mpr ⟨x,(Finset.mem_inter.mp hx').2,rfl⟩
  have hey : (y,extIndex L y e) ∈ (Tr L).ends (Sum.inr e) :=
    Finset.mem_map.mpr ⟨y,hy'.2,rfl⟩
  exact ⟨Sum.inr e,Finset.mem_univ _,one_end_cut (Tr L) F _ hex hey
    ((fS _ _).1 (Finset.mem_inter.mp hx').1) (fun hh => hyS ((fS _ _).2 hh))⟩

theorem tr_eligible (hconn : eligible H Finset.univ) : eligible (Tr L) Finset.univ := by
  unfold eligible at hconn ⊢
  obtain ⟨⟨v,_⟩,hc,_⟩ := hconn
  refine ⟨⟨(v,0),Finset.mem_univ _⟩,?_,?_⟩
  · simp only [allEdgesInside] at hc ⊢
    exact tr_connected L hc
  · intro j _
    rw [allEdgesInside]
    unfold subdegree
    simp [ports,(Tr L).cubic]

#print axioms tr_connected
#print axioms tr_eligible
end
end TIR2.V81.Triangle
