import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

namespace TIR3.StirlingRegroup
noncomputable section
open Classical
open scoped BigOperators

abbrev Unlabeled (k l : ℕ) := {r : Setoid (Fin k) // Nat.card (Quotient r) = l}
abbrev Onto (k l : ℕ) := {f : Fin k → Fin l // Function.Surjective f}

/-- A set partition is represented by its equivalence relation; the number
of blocks is the cardinality of its quotient. -/
def stirlingSecond (k l : ℕ) : ℕ := Nat.card (Unlabeled k l)

instance finiteSetoid (α : Type*) [Finite α] : Finite (Setoid α) := by
  letI : Fintype α := Fintype.ofFinite α
  exact Finite.of_injective (fun r : Setoid α => fun p : α × α => if r.r p.1 p.2 then true else false) <| by
      intro r s h
      apply Setoid.ext
      intro a b
      have H := congrFun h (a,b)
      by_cases h₁ : r.r a b <;> by_cases h₂ : s.r a b <;> simp_all

def labelToOnto (k l : ℕ) :
    (Σ r : Unlabeled k l, Quotient r.1 ≃ Fin l) → Onto k l :=
  fun ⟨r,e⟩ => ⟨fun x => e (Quotient.mk _ x), by
    intro y
    obtain ⟨x,hx⟩ := Quotient.exists_rep (e.symm y)
    exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply y)⟩⟩

theorem labelToOnto_bij (k l : ℕ) : Function.Bijective (labelToOnto k l) := by
  constructor
  · rintro ⟨⟨r, hr⟩, e⟩ ⟨⟨s, hs⟩, d⟩ h
    have H (x : Fin k) : e (Quotient.mk _ x) = d (Quotient.mk _ x) :=
      congrFun (congrArg Subtype.val h) x
    have hrs : r = s := by
      apply Setoid.ext
      intro a b
      constructor
      · intro hh
        exact Quotient.exact (d.injective ((H a).symm.trans ((congrArg e (Quotient.sound hh)).trans (H b))))
      · intro hh
        exact Quotient.exact (e.injective ((H a).trans ((congrArg d (Quotient.sound hh)).trans (H b).symm)))
    subst s
    have hed : e = d := by
      apply Equiv.ext
      intro x
      exact Quotient.inductionOn x H
    subst d
    rfl
  · intro f
    let e := Setoid.quotientKerEquivOfSurjective f.1 f.2
    have hc : Nat.card (Quotient (Setoid.ker f.1)) = l := by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨⟨⟨Setoid.ker f.1,hc⟩,e⟩,Subtype.ext ?_⟩
    funext x
    rfl

theorem card_onto (k l : ℕ) : Nat.card (Onto k l) = l.factorial * stirlingSecond k l := by
  letI : Fintype (Unlabeled k l) := Fintype.ofFinite _
  letI (r : Unlabeled k l) : Fintype (Quotient r.1) := Fintype.ofFinite _
  let e := Equiv.ofBijective _ (labelToOnto_bij k l)
  rw [← Nat.card_congr e, Nat.card_sigma]
  have H (r : Unlabeled k l) : Nat.card (Quotient r.1 ≃ Fin l) = l.factorial := by
    have hc : Fintype.card (Quotient r.1) = l := by
      rw [← Nat.card_eq_fintype_card]
      exact r.property
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq (hc.trans (Fintype.card_fin l).symm)), hc]
  simp only [H,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  rw [← Nat.card_eq_fintype_card,mul_comm]
  rfl

#print axioms card_onto

variable {m : ℕ}

abbrev Img (k : ℕ) (D : Finset (Fin m)) :=
  {f : Fin k → Fin m // Finset.univ.image f = D}

/-- Factor any map through its exact image. -/
def imgEquivOnto (k : ℕ) (D : Finset (Fin m)) :
    Img k D ≃ Onto k D.card := by
  let e : D ≃ Fin D.card := Finset.equivFin D
  let F : Onto k D.card → Img k D := fun f => ⟨fun i => (e.symm (f.1 i)).1, by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (e.symm (f.1 i)).2
    · intro hx
      obtain ⟨i,hi⟩ := f.2 (e ⟨x,hx⟩)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _, by simp [hi]⟩⟩
  apply (Equiv.ofBijective F ?_).symm
  constructor
  · intro f g h
    apply Subtype.ext
    funext i
    exact e.symm.injective (Subtype.ext (congrFun (congrArg Subtype.val h) i))
  · intro f
    have H (i : Fin k) : f.1 i ∈ D := by
      exact (congrArg (fun T => f.1 i ∈ T) f.2).mp (Finset.mem_image_of_mem f.1 (Finset.mem_univ i))
    refine ⟨⟨fun i => e ⟨f.1 i, H i⟩, ?_⟩, Subtype.ext ?_⟩
    · intro j
      have hh : (e.symm j).1 ∈ Finset.univ.image f.1 :=
        (congrArg (fun T => (e.symm j).1 ∈ T) f.2).mpr (e.symm j).2
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
      exact ⟨i, (congrArg e (Subtype.ext hi)).trans (e.apply_symm_apply j)⟩
    · funext i
      change (e.symm (e ⟨f.1 i, H i⟩)).1 = f.1 i
      simp

abbrev Supersets (S : Finset (Fin m)) (l : ℕ) :=
  {D : Finset (Fin m) // S ⊆ D ∧ D.card = l}
abbrev ImageSize (k : ℕ) (S : Finset (Fin m)) (l : ℕ) :=
  {f : Fin k → Fin m // S ⊆ Finset.univ.image f ∧ (Finset.univ.image f).card = l}

/-- Distinguish the choice of image from the map with that image. -/
def imageSizeEquiv (k l : ℕ) (S : Finset (Fin m)) :
    ImageSize k S l ≃ (Σ D : Supersets S l, Img k D.1) where
  toFun f := ⟨⟨Finset.univ.image f.1, f.2⟩, ⟨f.1,rfl⟩⟩
  invFun x := ⟨x.2.1, x.2.2.symm ▸ x.1.2⟩
  left_inv f := by cases f; rfl
  right_inv := by
    rintro ⟨⟨D,hD⟩,⟨f,hf⟩⟩
    change Finset.univ.image f = D at hf
    subst D
    rfl

def supersetsEquiv (S : Finset (Fin m)) (l : ℕ) (h : S.card ≤ l) :
    Supersets S l ≃ ↑(Finset.powersetCard (l-S.card) Sᶜ) := by
  let F : Supersets S l → ↑(Finset.powersetCard (l-S.card) Sᶜ) := fun D => ⟨D.1 \ S, by
    apply Finset.mem_powersetCard.mpr
    refine ⟨fun x hx => ?_,?_⟩
    · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · rw [Finset.card_sdiff D.2.1, D.2.2]⟩
  apply Equiv.ofBijective F
  constructor
  · intro D E hEq
    apply Subtype.ext
    have hh := congrArg Subtype.val hEq
    calc D.1 = D.1 \ S ∪ S := (Finset.sdiff_union_of_subset D.2.1).symm
      _ = E.1 \ S ∪ S := congrArg (fun T => T ∪ S) hh
      _ = E.1 := Finset.sdiff_union_of_subset E.2.1
  · intro D
    have hD := Finset.mem_powersetCard.mp D.2
    have hd : Disjoint D.1 S := Finset.disjoint_left.mpr fun x hx hs =>
      (Finset.mem_compl.mp (hD.1 hx)) hs
    refine ⟨⟨D.1 ∪ S,Finset.subset_union_right,?_⟩,Subtype.ext ?_⟩
    · rw [Finset.card_union_of_disjoint hd, hD.2, Nat.sub_add_cancel h]
    · change (D.1 ∪ S) \ S = D.1
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hp,hs⟩ => hp.resolve_right hs, fun hx =>
        ⟨Or.inl hx,Finset.mem_compl.mp (hD.1 hx)⟩⟩

theorem card_image_size (k l : ℕ) (S : Finset (Fin m)) (h : S.card ≤ l) :
    Nat.card (ImageSize k S l) =
      (m-S.card).choose (l-S.card) * (l.factorial * stirlingSecond k l) := by
  letI : Fintype (Supersets S l) := Fintype.ofFinite _
  rw [Nat.card_congr (imageSizeEquiv k l S), Nat.card_sigma]
  have hI (D : Supersets S l) : Nat.card (Img k D.1) = l.factorial * stirlingSecond k l := by
    rw [Nat.card_congr (imgEquivOnto k D.1),card_onto,D.2.2]
  simp_rw [hI]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_congr (supersetsEquiv S l h),Nat.card_eq_fintype_card,Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_compl,Fintype.card_fin]
  rfl


/-- Group image-dependent weights by the number of distinct selected coordinates. -/
theorem sum_image_weights {A : Type*} [AddCommMonoid A]
    (k : ℕ) (S : Finset (Fin m)) (w : ℕ → A) :
    (∑ f : Fin k → Fin m, if S ⊆ Finset.univ.image f then w (Finset.univ.image f).card else 0) =
    ∑ l ∈ Finset.Icc S.card (min k m),
      ((m-S.card).choose (l-S.card) * (l.factorial * stirlingSecond k l)) • w l := by
  let F : Finset (Fin k → Fin m) := Finset.univ.filter fun f => S ⊆ Finset.univ.image f
  let c (f : Fin k → Fin m) := (Finset.univ.image f).card
  have hc : ∀ f ∈ F, c f ∈ Finset.Icc S.card (min k m) := by
    intro f hf
    apply Finset.mem_Icc.mpr
    refine ⟨Finset.card_le_card (Finset.mem_filter.mp hf).2, le_min ?_ ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · exact (Finset.card_le_univ _).trans (by simp)
  rw [← Finset.sum_filter]
  change (∑ f ∈ F, w (c f)) = _
  rw [← Finset.sum_fiberwise_of_maps_to' hc]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.sum_const]
  congr 1
  let e : ↑(F.filter fun f => c f = l) ≃ ImageSize k S l :=
    Equiv.subtypeEquivRight fun f => by simp [F,c, and_assoc]
  have hcard := (Finset.card_eq_of_equiv_fintype e).trans
    (Nat.card_eq_fintype_card (α := ImageSize k S l)).symm
  exact hcard.trans (card_image_size k l S (Finset.mem_Icc.mp hl).1)

#print axioms card_image_size
#print axioms sum_image_weights
end
end TIR3.StirlingRegroup
