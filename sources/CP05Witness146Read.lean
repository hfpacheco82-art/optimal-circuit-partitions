import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators
open Finset
namespace TIR2.CP05.Witness146
noncomputable section

def reading {Ω : Type*} [DecidableEq Ω] (H C : Finset Ω) : ℕ :=
  (H ∩ C).card % 2

def row {I Ω : Type*} [DecidableEq Ω]
    (loc : I ↪ Ω) (star corner : Ω) (S : Finset I) : Finset Ω :=
  insert star (if Odd S.card then insert corner (S.map loc) else S.map loc)

variable {I Ω : Type*} [DecidableEq Ω] (loc : I ↪ Ω) (star corner : Ω)
variable (hs : ∀ i, star ≠ loc i) (hc : ∀ i, corner ≠ loc i) (he : star ≠ corner)

include hs hc he in
theorem row_card (S : Finset I) :
    (row loc star corner S).card = 1 + S.card + S.card % 2 := by
  classical
  have nhs : star ∉ S.map loc := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hm
    exact hs i hi.symm
  have nhc : corner ∉ S.map loc := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hm
    exact hc i hi.symm
  unfold row
  by_cases ho : Odd S.card
  · have H : star ∉ insert corner (S.map loc) := by simp [he,nhs]
    simp [ho,H,nhc,Nat.odd_iff.mp ho]
    omega
  · have H : S.card % 2 = 0 := by
      rw [Nat.odd_iff] at ho
      omega
    simp [ho,nhs,H]
    omega

include hs hc he in
theorem row_odd (S : Finset I) : Odd (row loc star corner S).card := by
  rw [row_card loc star corner hs hc he,Nat.odd_iff]
  omega

variable {J : Type*} [Fintype J] [DecidableEq J] [DecidableEq I]

theorem total_inter_card (H : Finset Ω) (C : J → Finset Ω)
    (cover : ∀ p : Ω, (Finset.univ.filter fun j => p ∈ C j).card = 1) :
    ∑ j, (H ∩ C j).card = H.card := by
  classical
  simp_rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter,cover,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

include hs in
theorem global_inter_card (S : Finset I) (x : Finset I) (U : Finset Ω)
    (hstar : star ∈ U) (hcorner : corner ∉ U)
    (hmark : ∀ i, loc i ∈ U ↔ i ∈ x) :
    (row loc star corner S ∩ U).card = 1 + (S ∩ x).card := by
  classical
  have HM : (S.map loc) ∩ U = (S ∩ x).map loc := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hy).1
      exact Finset.mem_map.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,(hmark i).mp (Finset.mem_inter.mp hy).2⟩,rfl⟩
    · intro hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨i,(Finset.mem_inter.mp hi).1,rfl⟩,
        (hmark i).mpr (Finset.mem_inter.mp hi).2⟩
  have Hstar : star ∉ (S ∩ x).map loc := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hm
    exact hs i hi.symm
  have E : row loc star corner S ∩ U = insert star ((S ∩ x).map loc) := by
    unfold row
    split <;> simp [Finset.insert_inter_of_mem,Finset.insert_inter_of_not_mem,hstar,hcorner,HM]
  rw [E,Finset.card_insert_of_not_mem Hstar,Finset.card_map,add_comm]

include hs hc he in
/-- Every closed column can meet at most one row occurrence: the exterior
corner, or the unique marker of its own block. The all-through column
accounts for the only parity interaction. -/
theorem literal_read_formula (S x : Finset I) (C : J → Finset Ω) (u : J)
    (cover : ∀ p : Ω, (Finset.univ.filter fun j => p ∈ C j).card = 1)
    (hsmall : ∀ j, j ≠ u → (row loc star corner S ∩ C j).card ≤ 1)
    (hstar : star ∈ C u) (hcorner : corner ∉ C u)
    (hmark : ∀ i, loc i ∈ C u ↔ i ∈ x) :
    ∑ j, reading (row loc star corner S) (C j) =
       S.card - (S ∩ x).card + (if Even (S ∩ x).card then 1 else 0) + S.card % 2 := by
  let H := row loc star corner S
  have E := total_inter_card H C cover
  have E' := global_inter_card loc star corner hs S x (C u) hstar hcorner hmark
  have Rc := row_card loc star corner hs hc he S
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)] at E ⊢
  change (∑ j ∈ Finset.univ.erase u, (H ∩ C j).card) + (H ∩ C u).card = H.card at E
  have h1 (j : J) (hj : j ∈ Finset.univ.erase u) : reading H (C j) = (H ∩ C j).card := by
    apply Nat.mod_eq_of_lt
    exact lt_of_le_of_lt (hsmall j (Finset.mem_erase.mp hj).1) (by decide)
  rw [Finset.sum_congr rfl h1]
  change _ + (H ∩ C u).card % 2 = _
  change (H ∩ C u).card = _ at E'
  change H.card = _ at Rc
  rw [E',Rc] at E
  rw [E']
  have hsub : (S ∩ x).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  simp only [Nat.even_iff]
  split <;> omega

end
#print axioms row_odd
#print axioms literal_read_formula
end TIR2.CP05.Witness146
