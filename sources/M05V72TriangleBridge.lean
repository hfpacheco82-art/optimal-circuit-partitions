import M05V72Rigidity

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M05.V72

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem triangle_eligible_automatic (S : Finset V) (hs : S.card = 3)
    (hi : (inside G S).card = 3) : eligible G S := by
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hn, ?_, ?_⟩
  · have image_eq : (inside G S).image G.ends = S.powersetCard 2 := by
      apply Finset.eq_of_subset_of_card_le
      · intro A hA
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hA
        exact Finset.mem_powersetCard.mpr ⟨(mem_inside_iff_endpoints G).mp he,G.loopless _⟩
      · rw [Finset.card_powersetCard,Finset.card_image_of_injective _ G.simple,hs,hi]
        decide
    intro A hA hAn hAp
    obtain ⟨u,hu⟩ := hAn
    obtain ⟨v,hv⟩ := Finset.sdiff_nonempty.mpr (fun hh => hAp (Finset.Subset.antisymm hA hh)) 
    obtain ⟨hvS,hvA⟩ := Finset.mem_sdiff.mp hv
    have hne : u ≠ v := by
      intro h; exact hvA (h ▸ hu)
    have hpair : ({u,v} : Finset V) ∈ S.powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.insert_subset_iff.mpr ⟨hA hu,Finset.singleton_subset_iff.mpr hvS⟩,?_⟩
      simp [hne]
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp (image_eq ▸ hpair)
    refine ⟨e,he,?_⟩
    rw [heq]
    have H : A ∩ ({u,v} : Finset V) = {u} := by
      ext w
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hw,h|h⟩
        · exact h
        · exact False.elim (hvA (h ▸ hw))
      · rintro rfl
        exact ⟨hu,Or.inl rfl⟩
    rw [H,Finset.card_singleton]
  · intro v hv
    have hmax (w : V) (hw : w∈S) : subdegree G (inside G S) w ≤ 2 := by
      have hh := subdegree_lt_component_card G S (inside G S) (Finset.Subset.refl _) hw
      omega
    have H := subgraph_handshake G S (inside G S) (Finset.Subset.refl _)
    have he := Finset.sum_erase_add (f := subdegree G (inside G S)) S hv
    have hsum := Finset.sum_le_sum (s := S.erase v)
      (fun w hw => hmax w (Finset.mem_of_mem_erase hw))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hv,hs] at hsum
    omega

theorem canonical_if_triangle_of_network {r : V → ℝ} (D : OptimalData G r)
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (S : Finset V) (hs : S.card = 3) (he : (inside G S).card = 3) :
    Canonical G D :=
  canonical_if_triangle G D hr cap total budget S (triangle_eligible_automatic G S hs he) hs he

end M05.V72
