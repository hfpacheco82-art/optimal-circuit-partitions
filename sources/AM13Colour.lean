import M05V70Rows

open Finset
open TIR2.Amigo05.V70
open scoped BigOperators

namespace TIR2.AM13.Colour
variable {C : Type*} [DecidableEq C]

def palette (w : Fin 4 → C) := univ.image w

def active (w : Fin 4 → C) (i : Fin 3) : Finset C :=
  ((row i).image w).filter fun c => Odd (((row i).filter fun j => w j = c).card)

theorem active_subset (w : Fin 4 → C) (i : Fin 3) : active w i ⊆ palette w := by
  intro c hc
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
  exact mem_image_of_mem w (mem_univ j)

theorem row_mem (i : Fin 3) (j : Fin 4) : j ∈ row i ↔ j.val ≠ i.val := by simp [row]

theorem active_distinct (w : Fin 4 → C) (i : Fin 3)
    (hinj : Set.InjOn w (row i : Set (Fin 4))) :
    active w i = (row i).image w := by
  apply filter_true_of_mem
  intro c hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  have E : (row i).filter (fun k => w k = w j) = {j} := by
    ext k
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => hinj h.1 hj h.2, fun h => by subst k; exact ⟨hj,rfl⟩⟩
  simp [E]

theorem palette_le_three (w : Fin 4 → C) (i : Fin 3)
    (hex : (active w i).card ≤ 1) : (palette w).card ≤ 3 := by
  by_contra! h
  have hcard : (palette w).card = (univ : Finset (Fin 4)).card := by
    have H := card_image_le (s := (univ : Finset (Fin 4))) (f := w)
    change (palette w).card ≤ _ at H
    simp at H ⊢
    omega
  have inj := (card_image_iff.mp hcard)
  have hi : Set.InjOn w (row i : Set (Fin 4)) := fun _ _ _ _ h => inj (mem_univ _) (mem_univ _) h
  rw [active_distinct w i hi, card_image_of_injOn hi, row_size] at hex
  omega

theorem triple_port (w : Fin 4 → C) (hc : (palette w).card = 3) :
    ∃ i : Fin 3, active w i = palette w := by
  have hnot : ¬ Function.Injective w := by
    intro hi
    have h := card_image_of_injective (univ : Finset (Fin 4)) hi
    change (palette w).card = _ at h
    simp [hc] at h
  have pairs : ∃ a b : Fin 4, a ≠ b ∧ w a = w b := by
    by_contra! H
    exact hnot (fun a b eq => by by_contra n; exact H a b n eq)
  have corner : ∃ i : Fin 3, ∃ b : Fin 4, b.val ≠ i.val ∧ w ⟨i.val,by omega⟩ = w b := by
    obtain ⟨a,b,hn,he⟩ := pairs
    by_cases ha : a.val < 3
    · exact ⟨⟨a.val,ha⟩,b,(fun h => hn (Fin.ext h.symm)),he⟩
    · have hb : b.val < 3 := by
        by_contra! h
        apply hn
        apply Fin.ext
        omega
      exact ⟨⟨b.val,hb⟩,a,(fun h => hn (Fin.ext h)),he.symm⟩
  obtain ⟨i,b,hb,he⟩ := corner
  have eq : (row i).image w = palette w := by
    apply Subset.antisymm
    · exact image_subset_image (subset_univ _)
    · intro c hm
      obtain ⟨j,_,rfl⟩ := mem_image.mp hm
      by_cases hj : j.val = i.val
      · have ej : j = (⟨i.val,by omega⟩ : Fin 4) := Fin.ext hj
        exact mem_image.mpr ⟨b,(row_mem i b).mpr hb,(he.symm.trans (congrArg w ej).symm)⟩
      · exact mem_image_of_mem _ ((row_mem _ _).mpr hj)
  have hi : Set.InjOn w (row i : Set (Fin 4)) :=
    card_image_iff.mp (by rw [eq,hc,row_size])
  exact ⟨i,(active_distinct w i hi).trans eq⟩

theorem three_palette_bound [Fintype C] (P : Fin 3 → Finset C)
    (twice : ∀ c : C, ∃ u v, u ≠ v ∧ c ∈ P u ∧ c ∈ P v)
    (localBound : ∀ u, (P u).card ≤ 3)
    (transfer : ∀ u, (P u).card = 3 → ∃ v, u ≠ v ∧ P v = P u) :
    Fintype.card C ≤ 3 := by
  classical
  by_cases ho : ∃ u, (P u).card = 3
  · obtain ⟨u,hu⟩ := ho
    obtain ⟨v,huv,hv⟩ := transfer u hu
    have hfull : P u = univ := by
      apply eq_univ_of_forall
      intro c
      by_contra h
      obtain ⟨a,b,hab,ha,hb⟩ := twice c
      have hau : a ≠ u := fun h' => h (h' ▸ ha)
      have hav : a ≠ v := fun h' => h (hv ▸ (h' ▸ ha))
      have hbu : b ≠ u := fun h' => h (h' ▸ hb)
      have hbv : b ≠ v := fun h' => h (hv ▸ (h' ▸ hb))
      exact (by decide : ¬ ∃ u v a b : Fin 3,
        u ≠ v ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ a ≠ b)
        ⟨u,v,a,b,huv,hau,hav,hbu,hbv,hab⟩
    rw [hfull,card_univ] at hu
    exact hu.le
  · have H : ∀ u, (P u).card ≤ 2 := fun u => by
      have := localBound u
      have : (P u).card ≠ 3 := fun e => ho ⟨u,e⟩
      omega
    let T (c : C) := (univ : Finset (Fin 3)).filter fun u => c ∈ P u
    have T2 (c : C) : 2 ≤ (T c).card := by
      obtain ⟨u,v,hn,hu,hv⟩ := twice c
      have S : ({u,v} : Finset (Fin 3)) ⊆ T c := by
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact mem_filter.mpr ⟨mem_univ _,hu⟩
        · obtain rfl := mem_singleton.mp ha
          exact mem_filter.mpr ⟨mem_univ _,hv⟩
      simpa [hn] using card_le_card S
    have eq : ∑ u, (P u).card = ∑ c, (T c).card := by
      simp only [T,card_filter,← sum_boole]
      rw [sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      simp [Finset.sum_boole, Finset.filter_mem_eq_inter]
    have left : 2 * Fintype.card C ≤ ∑ c, (T c).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := (univ : Finset C)) (fun c _ => T2 c))
    have right : ∑ u, (P u).card ≤ 6 := by
      simpa using (sum_le_sum (s := (univ : Finset (Fin 3))) (fun u _ => H u))
    omega

#print axioms active_distinct
#print axioms palette_le_three
#print axioms triple_port
#print axioms three_palette_bound
end TIR2.AM13.Colour
