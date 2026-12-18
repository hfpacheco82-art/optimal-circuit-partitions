import Mathlib.Tactic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card

open scoped symmDiff

namespace TIR2.V57
namespace Geometry

variable {V E : Type*} [DecidableEq E]

structure CubicPorts (V E : Type*) [DecidableEq E] where
  ports : V → Finset E
  cubic : ∀ a, (ports a).card = 3
  simple : ∀ ⦃a b⦄, a ≠ b → (ports a ∩ ports b).card ≤ 1

variable (G : CubicPorts V E)

def Corner (v : V) (A : Finset E) : Prop := A.card = 2 ∧ A ⊆ G.ports v

def Adj (a b : V) : Prop := ∃ e, e ∈ G.ports a ∧ e ∈ G.ports b

def Diamond (a b : V) : Prop :=
  ∃ x y, x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
    Adj G a b ∧ Adj G x a ∧ Adj G x b ∧ Adj G y a ∧ Adj G y b

theorem symmDiff_card (A B : Finset E) :
    (A ∆ B).card + 2*(A∩B).card = A.card+B.card := by
  have E₁ : A ∆ B = (A ∪ B) \ (A ∩ B) := by
    ext x; simp [Finset.mem_symmDiff]; tauto
  have h : A∩B ⊆ A∪B := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hx).1)
  have H := Finset.card_sdiff_add_card_eq_card h
  rw [← E₁] at H
  have H' := Finset.card_union_add_card_inter A B
  omega

theorem two_ports_unique (a b : V) (A : Finset E) (h : A.card = 2)
    (ha : A ⊆ G.ports a) (hb : A ⊆ G.ports b) : a = b := by
  by_contra hn
  have H : A ⊆ G.ports a ∩ G.ports b := fun _ h => Finset.mem_inter.mpr ⟨ha h,hb h⟩
  have hh := Finset.card_le_card H
  have hh' := G.simple hn
  omega

theorem eq_of_subset_same_card {A B : Finset E} (h : A ⊆ B) (hc : A.card = B.card) : A = B :=
  Finset.eq_of_subset_of_card_le h hc.ge

theorem adjacent_pair_cut {a b : V} (hab : a ≠ b)
    {A B : Finset E} (hA : A.card = 2) (hB : B.card = 2)
    (hxor : G.ports a ∆ G.ports b = A ∆ B) :
    ∃ e, G.ports a ∩ G.ports b = {e} ∧ Disjoint A B ∧
      A ∪ B = (G.ports a).erase e ∪ (G.ports b).erase e := by
  have hp := symmDiff_card (G.ports a) (G.ports b)
  have hc := symmDiff_card A B
  rw [hxor] at hp
  simp only [G.cubic,hA,hB] at hp hc
  have hi := G.simple hab
  have H : (G.ports a ∩ G.ports b).card = 1 ∧ (A∩B).card = 0 := by omega
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp H.1
  have hdis : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp H.2)
  refine ⟨e,he,hdis,?_⟩
  ext x
  have hx : (x ∈ G.ports a ∧ x ∈ G.ports b) ↔ x = e := by
    rw [← Finset.mem_inter,he,Finset.mem_singleton]
  have hx' : ¬ (x∈A ∧ x∈B) := fun h => Finset.disjoint_left.mp hdis h.1 h.2
  have Hx := congrArg (fun S : Finset E => x ∈ S) hxor
  simp only [Finset.mem_symmDiff] at Hx
  simp only [Finset.mem_union,Finset.mem_erase]
  tauto

private theorem erased_halves {a b : V} {e : E}
    (he : G.ports a ∩ G.ports b = {e}) :
    ((G.ports a).erase e).card = 2 ∧ ((G.ports b).erase e).card = 2 ∧
      Disjoint ((G.ports a).erase e) ((G.ports b).erase e) := by
  have hh : e ∈ G.ports a ∩ G.ports b := by rw [he]; simp
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hh
  refine ⟨by simp [Finset.card_erase_of_mem ha,G.cubic],
    by simp [Finset.card_erase_of_mem hb,G.cubic],?_⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h : x ∈ G.ports a ∩ G.ports b :=
    Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx,Finset.mem_of_mem_erase hy⟩
  rw [he,Finset.mem_singleton] at h
  exact (Finset.mem_erase.mp hx).1 h

private theorem mix_ne {a b x : V} {e : E} {A : Finset E}
    (he : G.ports a ∩ G.ports b = {e}) (hA : Corner G x A)
    (hu : ¬ A ⊆ (G.ports a).erase e) (hv : ¬ A ⊆ (G.ports b).erase e)
    (hcover : A ⊆ (G.ports a).erase e ∪ (G.ports b).erase e) :
    x ≠ a ∧ x ≠ b ∧ Adj G x a ∧ Adj G x b := by
  classical
  have H : e ∉ A := by intro hf; simpa using hcover hf
  obtain ⟨r,hr,hru⟩ := Finset.not_subset.mp hv
  obtain ⟨s,hs,hsv⟩ := Finset.not_subset.mp hu
  have hra : r ∈ (G.ports a).erase e := (Finset.mem_union.mp (hcover hr)).resolve_right hru
  have hsb : s ∈ (G.ports b).erase e := (Finset.mem_union.mp (hcover hs)).resolve_left hsv
  have Hxa : x ≠ a := by
    intro hx
    apply hu
    intro E hE
    exact Finset.mem_erase.mpr ⟨fun h => H (h ▸ hE), hx ▸ hA.2 hE⟩
  have Hxb : x ≠ b := by
    intro hx
    apply hv
    intro E hE
    exact Finset.mem_erase.mpr ⟨fun h => H (h ▸ hE), hx ▸ hA.2 hE⟩
  exact ⟨Hxa,Hxb,⟨r,hA.2 hr,Finset.mem_of_mem_erase hra⟩,
    ⟨s,hA.2 hs,Finset.mem_of_mem_erase hsb⟩⟩

/-- Two stars and two corners in a zero-sum column: either the canonical
interface cut, or a genuine diamond (not necessarily induced). -/
theorem two_star_two_corner {a b x y : V} (hab : a ≠ b)
    {A B : Finset E} (hA : Corner G x A) (hB : Corner G y B)
    (hxor : G.ports a ∆ G.ports b = A ∆ B) :
    (∃ e, G.ports a ∩ G.ports b = {e} ∧
      ((x = a ∧ y = b ∧ A = (G.ports a).erase e ∧ B = (G.ports b).erase e) ∨
       (x = b ∧ y = a ∧ A = (G.ports b).erase e ∧ B = (G.ports a).erase e))) ∨
    Diamond G a b := by
  classical
  obtain ⟨e,he,hd,hunion⟩ := adjacent_pair_cut G hab hA.1 hB.1 hxor
  obtain ⟨hU,hV,hUV⟩ := erased_halves G he
  let U := (G.ports a).erase e
  let V' := (G.ports b).erase e
  change U.card = 2 at hU
  change V'.card = 2 at hV
  change Disjoint U V' at hUV
  change A ∪ B = U ∪ V' at hunion
  have acover : A ⊆ U ∪ V' := fun x hx => hunion ▸ Finset.mem_union.mpr (Or.inl hx)
  have bcover : B ⊆ U ∪ V' := fun x hx => hunion ▸ Finset.mem_union.mpr (Or.inr hx)
  have swap {P Q : Finset E} (h : A = P) (hu : P ∪ Q = U ∪ V')
      (hq : Disjoint P Q) : B = Q := by
    ext z
    have H := congrArg (fun S : Finset E => z ∈ S) (hunion.trans hu.symm)
    have H' : ¬ (z ∈ P ∧ z ∈ B) := fun s => Finset.disjoint_left.mp hd (h ▸ s.1) s.2
    have H'' : ¬ (z ∈ P ∧ z ∈ Q) := fun s => Finset.disjoint_left.mp hq s.1 s.2
    rw [h] at H
    simp only [Finset.mem_union] at H
    tauto
  by_cases haU : A ⊆ U
  · have HA := eq_of_subset_same_card haU (hA.1.trans hU.symm)
    have HB := swap HA rfl hUV
    left
    exact ⟨e,he,Or.inl ⟨two_ports_unique G x a A hA.1 hA.2
      (haU.trans (Finset.erase_subset _ _)), two_ports_unique G y b B hB.1 hB.2
      (by rw [HB]; exact Finset.erase_subset _ _),HA,HB⟩⟩
  by_cases haV : A ⊆ V'
  · have HA := eq_of_subset_same_card haV (hA.1.trans hV.symm)
    have HB := swap HA (Finset.union_comm _ _) hUV.symm
    left
    exact ⟨e,he,Or.inr ⟨two_ports_unique G x b A hA.1 hA.2
      (haV.trans (Finset.erase_subset _ _)), two_ports_unique G y a B hB.1 hB.2
      (by rw [HB]; exact Finset.erase_subset _ _),HA,HB⟩⟩
  have hbu : ¬ B ⊆ U := by
    intro h
    apply haV
    have HB := eq_of_subset_same_card h (hB.1.trans hU.symm)
    intro z hz
    have hnot : z ∉ U := by
      intro hu
      exact Finset.disjoint_left.mp hd hz (HB.symm ▸ hu)
    exact (Finset.mem_union.mp (acover hz)).resolve_left hnot
  have hbv : ¬ B ⊆ V' := by
    intro h
    apply haU
    have HB := eq_of_subset_same_card h (hB.1.trans hV.symm)
    intro z hz
    have hnot : z ∉ V' := by
      intro hv
      exact Finset.disjoint_left.mp hd hz (HB.symm ▸ hv)
    exact (Finset.mem_union.mp (acover hz)).resolve_right hnot
  obtain ⟨hxa,hxb,hx1,hx2⟩ := mix_ne G he hA haU haV acover
  obtain ⟨hya,hyb,hy1,hy2⟩ := mix_ne G he hB hbu hbv bcover
  have hxy : x ≠ y := by
    intro H
    subst y
    have le : (A ∪ B).card ≤ (G.ports x).card :=
      Finset.card_le_card (Finset.union_subset hA.2 hB.2)
    have hu := Finset.card_union_of_disjoint hd
    rw [G.cubic, hu, hA.1,hB.1] at le
    omega
  have hh : e ∈ G.ports a ∩ G.ports b := by rw [he]; simp
  exact Or.inr ⟨x,y,hxy,hxa,hxb,hya,hyb,
    ⟨e,(Finset.mem_inter.mp hh).1,(Finset.mem_inter.mp hh).2⟩,hx1,hx2,hy1,hy2⟩

end Geometry
end TIR2.V57

#print axioms TIR2.V57.Geometry.symmDiff_card
#print axioms TIR2.V57.Geometry.adjacent_pair_cut
#print axioms TIR2.V57.Geometry.two_star_two_corner
