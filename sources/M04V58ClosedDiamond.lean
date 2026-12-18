import V57Catalogue

open scoped BigOperators

namespace TIR2.V58
open TIR2.V57
open TIR2.V57.Geometry

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem inside_card_le_choose (S : Finset V) :
    (inside G S).card ≤ Nat.choose S.card 2 := by
  rw [← Finset.card_image_of_injective (inside G S) G.simple, ← Finset.card_powersetCard]
  apply Finset.card_le_card
  intro F hF
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hF
  exact Finset.mem_powersetCard.mpr ⟨(inside_iff_ends G).mp he,G.loopless e⟩

theorem single_corner_cut (S : Finset V) (x : V) (A : Finset E)
    (hz : ZeroHits G S {(x,A)}) : cut G S = A := by
  ext e
  have h := hz e
  unfold allHits at h
  rw [Finset.sum_singleton,← Finset.sum_filter,Finset.filter_mem_eq_inter] at h
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have ha := Finset.card_le_card (Finset.inter_subset_right : S ∩ G.ends e ⊆ G.ends e)
  rw [G.loopless] at ha
  simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
  have cas : (S∩G.ends e).card = 0 ∨ (S∩G.ends e).card = 1 ∨ (S∩G.ends e).card = 2 := by omega
  rcases cas with ht|ht|ht <;> by_cases H : e ∈ A <;> norm_num [ht,H,Nat.even_iff] at h ⊢

theorem four_star_corner_is_external
    (S : Finset V) (x : V) (A : Finset E) (hS : S.card = 4)
    (hA : Corner (toCubicPorts G) x A) (heq : cut G S = A) :
    x ∉ S := by
  intro hx
  let T := S.erase x
  have hT : T.card = 3 := by simp [T, Finset.card_erase_of_mem hx, hS]
  have hTI : (inside G T).card ≤ 3 := by
    have H := inside_card_le_choose G T
    rw [hT] at H
    exact H
  have hinside : ∀ e ∈ inside G S, e ∈ inside G T ∨ e ∈ (inside G S ∩ ports G x) := by
    intro e he
    by_cases h : x ∈ G.ends e
    · exact Or.inr (Finset.mem_inter.mpr ⟨he,(mem_ports G x e).mpr h⟩)
    · apply Or.inl
      apply (inside_iff_ends G).mpr
      intro v hv
      exact Finset.mem_erase.mpr ⟨fun h' => h (h' ▸ hv), (inside_iff_ends G).mp he hv⟩
  have SS : inside G S ⊆ inside G T ∪ (inside G S ∩ ports G x) := by
    intro e he
    exact Finset.mem_union.mpr (hinside e he)
  have SI := (Finset.card_le_card SS).trans (Finset.card_union_le _ _)
  have A2 : A.card = 2 := hA.1
  have I5 : (inside G S).card = 5 :=
    four_star_boundary_count G S hS (by rwa [heq])
  have Ad : Disjoint A (inside G S ∩ ports G x) := by
    apply Finset.disjoint_left.mpr
    intro e h1 h2
    have h1' : e ∈ cut G S := by rwa [heq]
    have h2' : e ∈ inside G S := (Finset.mem_inter.mp h2).1
    simp [cut] at h1'
    simp [inside] at h2'
    omega
  have Sub : A ∪ (inside G S ∩ ports G x) ⊆ ports G x :=
    Finset.union_subset hA.2 Finset.inter_subset_right
  have C := Finset.card_le_card Sub
  rw [Finset.card_union_of_disjoint Ad, A2] at C
  have D : (ports G x).card = 3 := G.cubic x
  omega

/-- Literal v58 Y shape: its corner is external, both boundary edges meet
that corner, and its flag support comprises exactly the five interior and
two boundary edges. -/
theorem four_star_closed_diamond_flags
    (S : Finset V) (x : V) (A : Finset E) (hS : S.card = 4)
    (hA : Corner (toCubicPorts G) x A) (hz : ZeroHits G S {(x,A)}) :
    x ∉ S ∧ A = cut G S ∧ (inside G S).card = 5 ∧
      flags G S {(x,A)} = inside G S ∪ cut G S := by
  have hcut := single_corner_cut G S x A hz
  have hx := four_star_corner_is_external G S x A hS hA hcut
  refine ⟨hx,hcut.symm,four_star_boundary_count G S hS (by rw [hcut]; exact hA.1),?_⟩
  have H (e : E) (v : V) (hv : v ∈ G.ends e) :
      Odd (localHits G S {(x,A)} v e) ↔ (v ∈ S ∨ (v = x ∧ e ∈ A)) := by
    unfold localHits
    rw [Finset.sum_singleton]
    simp only [Prod.fst,Prod.snd, hv,and_true]
    by_cases hV : v ∈ S
    · have hNe : x ≠ v := fun h => hx (h ▸ hV)
      norm_num [hV,hNe,Nat.odd_iff]
    · by_cases hX : x = v
      · subst x
        by_cases hE : e ∈ A <;> norm_num [hV,hE,Nat.odd_iff]
      · have hX' : v ≠ x := Ne.symm hX
        simp [hV,hX,hX',Nat.odd_iff]
  have rem (e : E) : e ∈ inside G S ∪ cut G S ↔ ∃ v ∈ G.ends e, v ∈ S := by
    have ha := Finset.card_le_card (Finset.inter_subset_right : S ∩ G.ends e ⊆ G.ends e)
    rw [G.loopless] at ha
    simp only [inside,cut,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    have pos : 0 < (S ∩ G.ends e).card ↔ ∃ v ∈ G.ends e, v ∈ S := by
      simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_inter,and_comm]
    rw [← pos]
    omega
  ext e
  simp only [flags, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨v,hv,ho⟩
    rcases (H e v hv).mp ho with hvS | ⟨_,heA⟩
    · exact (rem e).mpr ⟨v,hv,hvS⟩
    · exact Finset.mem_union_right _ (hcut.symm ▸ heA)
  · intro he
    obtain ⟨v,hv,hvS⟩ := (rem e).mp he
    exact ⟨v,hv,(H e v hv).mpr (Or.inl hvS)⟩

/-- The two boundary edges of a four-star/one-corner column run from the
same outside corner to distinct internal tips. -/
theorem closed_diamond_two_distinct_tips
    (S : Finset V) (x : V) (A : Finset E) (hS : S.card = 4)
    (hA : Corner (toCubicPorts G) x A) (hz : ZeroHits G S {(x,A)}) :
    ∃ e f : E, ∃ y z : V,
       e ≠ f ∧ y ≠ z ∧ y ∈ S ∧ z ∈ S ∧ A = {e,f} ∧
       G.ends e = {x,y} ∧ G.ends f = {x,z} := by
  obtain ⟨hx,hcut,-,-⟩ := four_star_closed_diamond_flags G S x A hS hA hz
  obtain ⟨e,f,hef,hEF⟩ := Finset.card_eq_two.mp hA.1
  have H (g : E) (hg : g ∈ A) : ∃ v ∈ S, G.ends g = {x,v} := by
    have hg' : g ∈ cut G S := hcut ▸ hg
    have HC : (S ∩ G.ends g).card = 1 := by simpa [cut] using hg'
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ G.ends g).card)
    obtain ⟨hvs,hvE⟩ := Finset.mem_inter.mp hv
    have xE : x ∈ G.ends g := (mem_ports G x g).mp (hA.2 hg)
    have hne : x ≠ v := fun h => hx (h.symm ▸ hvs)
    refine ⟨v,hvs,?_⟩
    symm
    exact Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨xE,Finset.singleton_subset_iff.mpr hvE⟩)
      (by simp [G.loopless,hne])
  obtain ⟨y,hy,he⟩ := H e (by simp [hEF])
  obtain ⟨z,hz',hf⟩ := H f (by simp [hEF])
  exact ⟨e,f,y,z,hef,fun h => hef (G.simple (by rw [he,hf,h])),
    hy,hz',hEF,he,hf⟩

end TIR2.V58

#print axioms TIR2.V58.inside_card_le_choose
#print axioms TIR2.V58.single_corner_cut
#print axioms TIR2.V58.four_star_corner_is_external
#print axioms TIR2.V58.four_star_closed_diamond_flags

#print axioms TIR2.V58.closed_diamond_two_distinct_tips
