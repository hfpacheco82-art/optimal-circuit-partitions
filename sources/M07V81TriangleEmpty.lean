import M07V81TrianglePrice
import M05V70Attainment

namespace TIR2.V81.Triangle
open TIR2.V57.Geometry TIR2.Amigo05.V70
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : Network V E} (L : Labelling H)

theorem block_no_ext_int_flags (m : Patch V) (hm : coherent (trLabel L) m) (v : V)
    (he : extFlags L m v = (false,false,false))
    (hi : intFlags L m v = (false,false,false)) :
    ∀ j : Fin 3, flags (m (v,j)) = (false,false,false) := by
  obtain ⟨h0,h1,h2⟩ := block_flags L m hm v
  intro j
  fin_cases j
  · simpa [he,hi] using h0
  · simpa [he,hi] using h1
  · simpa [he,hi] using h2

theorem corner_price (r : ℝ) : localPrice r cornerTrio = 1 := by
  norm_num [localPrice,flags,A,B,P,wt,wc,cornerTrio,bit]
  ring

theorem no_ext_nonempty_price (m : Patch V) (hm : coherent (trLabel L) m) (v : V)
    (he : extFlags L m v = (false,false,false))
    (hn : ∃ j : Fin 3, m (v,j) ≠ zeroMask)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1/18) : 1 ≤ blockPrice r m v := by
  by_cases hi : intFlags L m v = (false,false,false)
  · obtain ⟨j,hj⟩ := hn
    have H := block_no_ext_int_flags L m hm v he hi j
    have ht : t (m (v,j)) = 0 := by simp [t,H]
    have hc := ((zero_flags_masks _).mp ht).resolve_left hj
    have hp : localPrice r (m (v,j)) = 1 := by rw [hc,corner_price]
    have hnn0 := local_nonneg (m (v,0)) r hr₀ hr₁
    have hnn1 := local_nonneg (m (v,1)) r hr₀ hr₁
    have hnn2 := local_nonneg (m (v,2)) r hr₀ hr₁
    unfold blockPrice
    fin_cases j
    · change localPrice r (m (v,0)) = 1 at hp
      linarith
    · change localPrice r (m (v,1)) = 1 at hp
      linarith
    · change localPrice r (m (v,2)) = 1 at hp
      linarith
  · have hh := block_lower L m hm v r hr₀ hr₁
    rw [he] at hh
    exact (interface_occupied_empty_exterior r _ hi).1.trans hh

theorem no_ext_tight_class (m : Patch V) (hm : minimal (trLabel L) m)
    (q : V → ℚ) (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1/6)
    (he : extSet L m = ∅) (ht : trPrice q m = 1) :
    (∃ u, m = singleTrio u) ∨ ∃ v, singleEdgeOrTriangle (intFlags L m v) ∧
      (∀ w, w ≠ v → ∀ j : Fin 3, m (w,j) = zeroMask) ∧
      ∀ j : Fin 3, m (v,j) = localWinner (flags (m (v,j))) := by
  have hex (v : V) : extFlags L m v = (false,false,false) := by simp [extFlags,he]
  have hr₀ (v : V) : 0 ≤ (q v:ℝ)/3 := by
    have z : (0:ℝ) ≤ q v := by exact_mod_cast h0 v
    linarith
  have hr₁ (v : V) : (q v:ℝ)/3 ≤ 1/18 := by
    have z : (q v:ℝ) ≤ ((1/6:ℚ):ℝ) := (Rat.cast_le (K := ℝ)).mpr (h1 v)
    push_cast at z
    linarith
  have lb (v : V) := block_lower L m hm.1 v _ (hr₀ v) (hr₁ v)
  have noExt (v : V) : ∀ j : Fin 3, 0 ≤ localPrice ((q v:ℝ)/3) (m (v,j)) :=
    fun j => local_nonneg _ _ (hr₀ v) (hr₁ v)
  have nn (v : V) : 0 ≤ blockPrice ((q v:ℝ)/3) m v :=
    add_nonneg (add_nonneg (noExt v 0) (noExt v 1)) (noExt v 2)
  by_cases hi : ∃ v, intFlags L m v ≠ (false,false,false)
  · obtain ⟨v,hv⟩ := hi
    have hprice := (interface_occupied_empty_exterior ((q v:ℝ)/3) _ hv).1
    have h := lb v
    rw [hex v] at h
    have h₂ : blockPrice ((q v:ℝ)/3) m v ≤ trPrice q m :=
      Finset.single_le_sum (f:=fun v => blockPrice ((q v:ℝ)/3) m v)
        (fun v _ => nn v) (Finset.mem_univ v)
    have hEq : blockPrice ((q v:ℝ)/3) m v = 1 :=
      le_antisymm (ht ▸ h₂) (hprice.trans h)
    have hIEq : interface ((q v:ℝ)/3) (false,false,false) (intFlags L m v) = 1 :=
      le_antisymm (hEq ▸ h) hprice
    refine Or.inr ⟨v,(interface_occupied_empty_exterior _ _ hv).2.mp hIEq,?_,?_⟩
    · intro w hw j
      by_contra hn
      have hw₁ := no_ext_nonempty_price L m hm.1 w (hex w) ⟨j,hn⟩ _ (hr₀ w) (hr₁ w)
      have hd : ({v,w} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hsum : ∑ u ∈ ({v,w} : Finset V), blockPrice ((q u:ℝ)/3) m u ≤ trPrice q m :=
        Finset.sum_le_sum_of_subset_of_nonneg hd (fun u _ _ => nn u)
      rw [Finset.sum_insert (by simpa using hw.symm),Finset.sum_singleton,hEq,ht] at hsum
      linarith
    · intro j
      obtain ⟨h0b,h1b,h2b⟩ := block_flags L m hm.1 v
      rw [← hex v, show _ = blockPrice ((q v:ℝ)/3) m v from hEq.symm] at hIEq
      simp only [interface,blockPrice,← h0b,← h1b,← h2b] at hIEq
      have lo (i : Fin 3) := local_bound_and_tight ((q v:ℝ)/3) (hr₀ v) (hr₁ v) (m (v,i))
      have h0 := (lo 0).1
      have h1 := (lo 1).1
      have h2 := (lo 2).1
      apply (lo j).2.mp
      fin_cases j
      · change localPrice _ (m (v,0)) = localMin _ (flags (m (v,0))); linarith
      · change localPrice _ (m (v,1)) = localMin _ (flags (m (v,1))); linarith
      · change localPrice _ (m (v,2)) = localMin _ (flags (m (v,2))); linarith
  · push_neg at hi
    obtain ⟨⟨v,j⟩,hj⟩ := hm.2.1
    have hF := block_no_ext_int_flags L m hm.1 v (hex v) (hi v) j
    exact Or.inl ⟨(v,j),isolated_nonempty_forces_trio (trLabel L) m hm _ hj (by simp [t,hF])⟩

#print axioms no_ext_tight_class
end
end TIR2.V81.Triangle
