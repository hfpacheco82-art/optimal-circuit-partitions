import CP07V96Incidence
import CP07V97Spectrum

open scoped BigOperators
namespace CP07V97
open TIR2.CP07.V96
noncomputable section

abbrev OpenVertices (c : ℕ) := Option (Fin c) ⊕ Option (Fin c)

/- Each edge is an occurrence, not a pair of piece indices; repeated
occurrences connecting the same pieces are allowed. -/
variable {E : Type*} [Fintype E] {c : ℕ}

def leftCount (v : OpenVertices c → Bit) : ℕ :=
  (Finset.univ.filter fun i : Fin c => v (.inl (some i)) = 1).card

def rightCount (v : OpenVertices c → Bit) : ℕ :=
  (Finset.univ.filter fun i : Fin c => v (.inr (some i)) = 1).card

def effect (v : OpenVertices c → Bit) : ℤ := leftCount v - (rightCount v : ℤ)

theorem one_component_image (l r : E → OpenVertices c)
    (connected : ∀ u v, component l r u = component l r v)
    (p : OpenVertices c → Bit) :
    (∃ mask : E → Bit, incidence l r mask = p) ↔ (∑ u, p u) = 0 := by
  classical
  change p ∈ LinearMap.range (incidence l r) ↔ _
  rw [incidence_range_eq_ker, LinearMap.mem_ker]
  have equal (co : Components l r) (u : OpenVertices c) : component l r u = co := by
    refine Quotient.inductionOn co ?_
    intro v
    exact connected u v
  constructor
  · intro h
    have H := congrFun h (component l r (.inl none))
    change (∑ u, if component l r u = component l r (.inl none) then p u else 0) = 0 at H
    rw [← H]
    apply Finset.sum_congr rfl
    intro u _
    rw [if_pos (equal _ u)]
  · intro h
    ext co
    change (∑ u, if component l r u = co then p u else 0) = 0
    rw [← h]
    apply Finset.sum_congr rfl
    intro u _
    rw [if_pos (equal _ u)]

/-- Range of the genuine occurrence incidence map of a connected overlap
with exactly c closed pieces on either side. The two passage coordinates
supply an available parity correction. -/
theorem connected_occurrence_spectrum (l r : E → OpenVertices c)
    (connected : ∀ u v, component l r u = component l r v) (d : ℤ) :
    (∃ mask : E → Bit, effect (incidence l r mask) = d) ↔ d ∈ OpenEffects c := by
  classical
  constructor
  · rintro ⟨mask,rfl⟩
    refine ⟨leftCount _,rightCount _,?_,?_,rfl⟩
    · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  · rintro ⟨x,y,hx,hy,rfl⟩
    obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin c))) (by simpa using hx)
    obtain ⟨B,_,hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin c))) (by simpa using hy)
    let p : OpenVertices c → Bit
      | .inl none => -((x : Bit)+(y : Bit))
      | .inr none => 0
      | .inl (some i) => if i ∈ A then 1 else 0
      | .inr (some i) => if i ∈ B then 1 else 0
    have htotal : (∑ u, p u) = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
      simp only [p]
      rw [Finset.sum_boole, Finset.sum_boole]
      simp [hA,hB]
      have hz : (2 : Bit) = 0 := by decide
      calc
        _ = ((x : Bit)+(y : Bit))*2 := by ring
        _ = 0 := by rw [hz,mul_zero]
    obtain ⟨mask,hm⟩ := (one_component_image l r connected p).mpr htotal
    refine ⟨mask,?_⟩
    rw [hm]
    have h01 (K : Finset (Fin c)) : (Finset.univ.filter
      (fun i => (if i ∈ K then (1 : Bit) else 0) = 1)) = K := by ext i; simp
    simp [effect,leftCount,rightCount,p,h01,hA,hB]

theorem v97_connected_overlap_rank {m : ℕ} (l r : E → OpenVertices (2*m))
    (connected : ∀ u v, component l r u = component l r v) :
    Module.finrank Bit (LinearMap.range (incidence l r)) = 4*m+1 := by
  classical
  letI : Fintype (Components l r) := Fintype.ofSurjective _ Quotient.mk''_surjective
  letI : Unique (Components l r) :=
    ⟨⟨component l r (.inl none)⟩, fun co => Quotient.inductionOn co (fun v => connected v _)⟩
  rw [incidence_finrank]
  simp
  omega

end
end CP07V97
