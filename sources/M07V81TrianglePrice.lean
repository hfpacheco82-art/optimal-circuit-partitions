import M07V81TriangleProject

namespace TIR2.V81.Triangle
open TIR2.V57.Geometry TIR2.Amigo05.V70
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : Network V E} (L : Labelling H)

theorem local_nonneg (m : Mask) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1/18) :
    0 ≤ localPrice r m := by
  refine le_trans ?_ (local_bound_and_tight r hr₀ hr₁ m).1
  generalize flags m = f
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> norm_num [localMin] <;> linarith

def baseMask (m : Patch V) : V → Mask := synthesis L (extSet L m)

theorem base_flags (m : Patch V) (v : V) :
    flags (baseMask L m v) = extFlags L m v :=
  buildFlags _ _ _

theorem base_nonempty (m : Patch V) (he : (extSet L m).Nonempty) :
    ∃ v, baseMask L m v ≠ zeroMask := by
  obtain ⟨e,he⟩ := he
  obtain ⟨v,u,hvu,he'⟩ := Finset.card_eq_two.mp (H.loopless e)
  have he'' : e ∈ localActive L (baseMask L m) v := by
    rw [baseMask,synthesis_active]
    exact Finset.mem_inter.mpr ⟨he,(mem_ports H v e).mpr (by simp [he'])⟩
  refine ⟨v,?_⟩
  intro h
  have K : localActive L (baseMask L m) v = localActive L (fun _ => zeroMask) v := by
    simp [localActive,h]
  rw [K,local_active_zero] at he''
  exact (Finset.not_mem_empty e) he''

theorem interfaceMin_base_aux (q : ℚ) (e : Flags) :
    interfaceMin ((q:ℝ)/3) e =
      ((TIR2.Amigo05.V70.localPrice q (buildMask e.1 e.2.1 e.2.2):ℚ):ℝ) := by
  obtain ⟨a,b,c⟩ := e
  cases a <;> cases b <;> cases c <;>
    push_cast <;>
    norm_num [interfaceMin,degree,TIR2.Amigo05.V70.localPrice,
      TIR2.Amigo05.V70.pointStar,TIR2.Amigo05.V70.oddMult,
      buildMask,k,s,t,flags,zeroMask,starMask] <;> norm_cast <;> push_cast <;> ring

def trPrice (q : V → ℚ) (m : Patch V) : ℝ :=
  ∑ v, blockPrice ((q v:ℝ)/3) m v

theorem trPrice_eq_sum (q : V → ℚ) (m : Patch V) :
    trPrice q m = ∑ u : TrVertex V, localPrice ((q u.1:ℝ)/3) (m u) := by
  rw [Fintype.sum_prod_type]
  simp [trPrice,blockPrice,Fin.sum_univ_succ,add_assoc]

theorem trPrice_nonempty_exterior (m : Patch V) (hm : coherent (trLabel L) m)
    (q : V → ℚ) (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1/6)
    (hb : geomBudget H q)
    (he : (extSet L m).Nonempty) :
    1 ≤ trPrice q m ∧
      (trPrice q m = 1 →
        (∑ v, TIR2.Amigo05.V70.localPrice (q v) (baseMask L m v)) = 1 ∧
        ∀ v, intFlags L m v = interfaceWinner (extFlags L m v) ∧
          ∀ j : Fin 3, m (v,j) = localWinner (flags (m (v,j)))) := by
  have b (v : V) := block_lower_tight L m hm v ((q v:ℝ)/3)
    (by
      have z : (0:ℝ) ≤ q v := by exact_mod_cast h0 v
      linarith)
    (by
      have z : (q v:ℝ) ≤ ((1/6:ℚ):ℝ) := (Rat.cast_le (K := ℝ)).mpr (h1 v)
      push_cast at z
      linarith)
  have hbase := M06.Bridge.coherent_positive_price L q h0 hb (baseMask L m)
    (synthesis_coherent L _) (base_nonempty L m he)
  let μ : V → ℝ := fun v => interfaceMin ((q v:ℝ)/3) (extFlags L m v)
  have hsum : ∑ v, μ v = ((∑ v, TIR2.Amigo05.V70.localPrice (q v) (baseMask L m v):ℚ):ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro v _
    exact interfaceMin_base_aux _ _
  have hone : (1:ℝ) ≤ ∑ v, μ v := by rw [hsum]; exact_mod_cast hbase
  have hlow : ∑ v, μ v ≤ trPrice q m := Finset.sum_le_sum (fun v _ => (b v).1)
  refine ⟨hone.trans hlow,fun hh => ?_⟩
  have hts : ∑ v, μ v = trPrice q m := by linarith
  refine ⟨?_,fun v => (b v).2.mp ?_⟩
  · have H' := hsum.symm.trans (hts.trans hh)
    exact_mod_cast H'
  · have hz : (∑ v, (blockPrice ((q v:ℝ)/3) m v - μ v)) = 0 := by
      rw [Finset.sum_sub_distrib,← trPrice,hts,sub_self]
    have hn (u : V) : 0 ≤ blockPrice ((q u:ℝ)/3) m u - μ u :=
      sub_nonneg.mpr (b u).1
    have hl := Finset.single_le_sum (f:=fun u => blockPrice ((q u:ℝ)/3) m u - μ u)
      (fun u _ => hn u) (Finset.mem_univ v)
    rw [hz] at hl
    have H' := (le_antisymm hl (hn v))
    exact sub_eq_zero.mp H'

set_option maxHeartbeats 1000000 in
theorem trPrice_all (m : Patch V) (hm : coherent (trLabel L) m)
    (hne : ∃ u, m u ≠ zeroMask)
    (q : V → ℚ) (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1/6)
    (hb : geomBudget H q) : 1 ≤ trPrice q m := by
  by_cases he : (extSet L m).Nonempty
  · exact (trPrice_nonempty_exterior L m hm q h0 h1 hb he).1
  have hex : ∀ v, extFlags L m v = (false,false,false) := by
    intro v
    have H' := Finset.not_nonempty_iff_eq_empty.mp he
    simp [extFlags,H']
  have hr₀ (v : V) : 0 ≤ (q v:ℝ)/3 := by
    have z : (0:ℝ) ≤ q v := by exact_mod_cast h0 v
    linarith
  have hr₁ (v : V) : (q v:ℝ)/3 ≤ 1/18 := by
    have z : (q v:ℝ) ≤ ((1/6:ℚ):ℝ) := (Rat.cast_le (K := ℝ)).mpr (h1 v)
    push_cast at z
    linarith
  have hnn (u : TrVertex V) : 0 ≤ localPrice ((q u.1:ℝ)/3) (m u) :=
    local_nonneg _ _ (hr₀ u.1) (hr₁ u.1)
  by_cases hi : ∃ v, intFlags L m v ≠ (false,false,false)
  · obtain ⟨v,hv⟩ := hi
    have h := (interface_occupied_empty_exterior ((q v:ℝ)/3) _ hv).1
    have h' := block_lower L m hm v _ (hr₀ v) (hr₁ v)
    rw [hex v] at h'
    exact (h.trans h').trans (Finset.single_le_sum (f:=fun v => blockPrice ((q v:ℝ)/3) m v)
      (fun u _ => add_nonneg (add_nonneg (hnn (u,0)) (hnn (u,1))) (hnn (u,2))) (Finset.mem_univ v))
  · push_neg at hi
    obtain ⟨⟨v,j⟩,hj⟩ := hne
    obtain ⟨hf0,hf1,hf2⟩ := block_flags L m hm v
    have hf : flags (m (v,j)) = (false,false,false) := by
      fin_cases j
      · change flags (m (v,0)) = _
        simpa [hex v,hi v] using hf0
      · change flags (m (v,1)) = _
        simpa [hex v,hi v] using hf1
      · change flags (m (v,2)) = _
        simpa [hex v,hi v] using hf2
    have ht : t (m (v,j)) = 0 := by simp [t,hf]
    have hC := ((zero_flags_masks _).mp ht).resolve_left hj
    have hp : localPrice ((q v:ℝ)/3) (m (v,j)) = 1 := by
      rw [hC]
      norm_num [localPrice,flags,A,B,P,wt,wc,cornerTrio,bit]
      ring
    have hbp : 1 ≤ blockPrice ((q v:ℝ)/3) m v := by
      have as0 := hnn (v,0)
      have as1 := hnn (v,1)
      have as2 := hnn (v,2)
      unfold blockPrice
      fin_cases j
      · change localPrice ((q v:ℝ)/3) (m (v,0)) = 1 at hp
        linarith
      · change localPrice ((q v:ℝ)/3) (m (v,1)) = 1 at hp
        linarith
      · change localPrice ((q v:ℝ)/3) (m (v,2)) = 1 at hp
        linarith
    have H' : blockPrice ((q v:ℝ)/3) m v ≤ trPrice q m :=
      Finset.single_le_sum (f:=fun v => blockPrice ((q v:ℝ)/3) m v)
        (fun u _ => add_nonneg (add_nonneg (hnn (u,0)) (hnn (u,1))) (hnn (u,2)))
        (Finset.mem_univ v)
    exact hbp.trans H'

/-- Tight exterior columns project to literal base edge columns or saturated
induced supports. All internal flags, and all point masks, are then forced. -/
theorem tight_ext_class (m : Patch V) (hm : coherent (trLabel L) m)
    (q : V → ℚ) (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1/6)
    (hb : geomBudget H q) (he : (extSet L m).Nonempty) (ht : trPrice q m = 1) :
    ((∃ e, baseMask L m = synthesis L {e}) ∨
      ∃ S, M05.Core.eligible H S ∧ (∑ v ∈ S, q v) + ((cut H S).card:ℚ)/6 = 1 ∧
        baseMask L m = synthesis L (inside H S)) ∧
    ∀ v, intFlags L m v = interfaceWinner (extFlags L m v) ∧
      ∀ j : Fin 3, m (v,j) = localWinner (flags (m (v,j))) := by
  obtain ⟨hp,hforce⟩ := (trPrice_nonempty_exterior L m hm q h0 h1 hb he).2 ht
  have hmin := M06.Bridge.tight_coherent_minimal L q (fun v => ⟨h0 v,h1 v⟩) hb
    (baseMask L m) (synthesis_coherent L _) (base_nonempty L m he) hp
  refine ⟨?_,hforce⟩
  rcases M06.Bridge.tight_column_dichotomy L q h0 hb (baseMask L m) hmin hp with h|h|h
  · obtain ⟨v,hv⟩ := h
    have H' := congrFun hv v
    unfold baseMask synthesis at H'
    have hc := buildCheap (decide (L.port v 0 ∈ extSet L m))
      (decide (L.port v 1 ∈ extSet L m)) (decide (L.port v 2 ∈ extSet L m))
    rw [H'] at hc
    simp [singleTrio,cornerTrio,lowMask,k,t,flags] at hc
  · exact Or.inl h
  · exact Or.inr h

#print axioms tight_ext_class
#print axioms trPrice_all
#print axioms trPrice_nonempty_exterior

end
end TIR2.V81.Triangle
