import M05V70Integrated
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {G : Network V E} (L : Labelling G)

noncomputable section

theorem real_exposure_cast (m : C → V → Mask) (c : C) :
    RealLP.exposure m c = (exposure m c:ℝ) := by
  unfold RealLP.exposure exposure
  push_cast
  norm_num

theorem real_optimum_support (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hf : LPFeasible m z)
    (hq : ∀ v, 0≤q v ∧ q v<1/6) (hb : geomBudget G q) (hb' : strictProperBudget G q)
    (ht : (∑ c, z c) = (Fintype.card V:ℝ) + ∑ v, (q v:ℝ)) :
    ∀ c, 0 < z c → (∃ v, m c = singleTrio v) ∨ (m c = fun _ => starMask) := by
  have hC (c : C) : 1 ≤ RealLP.columnPrice m (fun v => (q v:ℝ)) c := by
    rw [RealLP.rational_to_real]
    have H := min_column_price L q (fun v => (hq v).1) hb (m c) (hmin c)
    exact_mod_cast H
  have hq' (v : V) : (q v:ℝ) < 1 / 6 := by
    have H : (q v:ℝ) < (((1:ℚ)/6:ℚ):ℝ) := Rat.cast_lt.mpr (hq v).2
    norm_num at H
    exact H
  obtain ⟨hSat,hh⟩ := RealLP.tight_and_saturated m z (fun v => (q v:ℝ)) hf.1 hq'
    hf.aggregate.1 hf.aggregate.2 (RealLP.real_flag_mass_of_odd_rows m z hf.2.2) hC ht
  have hshape (c : C) (hc : 0 < z c) :
      (∃ v, m c = singleTrio v) ∨ (m c = fun _ => starMask) ∨
      ((activeVertices (m c)).card = 2 ∧ ∀ v ∈ activeVertices (m c), t (m c v) = 1) := by
    have H := hh c hc
    rw [RealLP.rational_to_real] at H
    have H' : (∑ v, localPrice (q v) (m c v))=1 := by exact_mod_cast H
    exact tight_columns_strict L q (fun v => (hq v).1) hb hb' (m c) (hmin c) H'
  have hy (c : C) (hc : 0<z c) : 0≤RealLP.exposure m c := by
    rcases hshape c hc with ⟨v,hv⟩| h | ⟨ha,hb⟩
    · unfold RealLP.exposure
      rw [hv]
      apply Finset.sum_nonneg
      intro u _
      by_cases h : u=v <;> simp [singleTrio,h,t,s,flags,cornerTrio,zeroMask]
    · unfold RealLP.exposure
      rw [h]
      simp [starMask,t,s,flags]
    · rw [real_exposure_cast,exposure_two_leaves m c ha hb]
      norm_num
  intro c hc
  rcases hshape c hc with h|h|⟨ha,hb⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hh' : 0<RealLP.exposure m c := by
      rw [real_exposure_cast,exposure_two_leaves m c ha hb]
      norm_num
    exact False.elim (hc.ne' (RealLP.exposure_excludes m z hf.1 hf.aggregate.2 hSat hy c hh'))

theorem owner_every_part [Nonempty V] (a : Option V) : ∃ p : V × Fin 4, owner p = a := by
  classical
  cases a with
  | none => exact ⟨(Classical.choice ‹Nonempty V›,3),by simp [owner]⟩
  | some v => exact ⟨(v,0),by simp [owner]⟩

theorem real_unique_partition [Nonempty V]
    (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hinj : Function.Injective m) (hf : LPFeasible m z)
    (hq : ∀ v, 0≤q v ∧ q v<1/6) (hb : geomBudget G q) (hb' : strictProperBudget G q)
    (ht : (∑ c, z c) = (Fintype.card V:ℝ) + ∑ v, (q v:ℝ))
    (part : Option V ↪ C) (hpart : ∀ a, m (part a) = partitionCols a) :
    (∀ c ∈ Set.range part, z c = 1) ∧ (∀ c ∉ Set.range part, z c = 0) := by
  classical
  have hh (c : C) (hc : 0<z c) : c ∈ Set.range part := by
    rcases real_optimum_support L m z q hmin hf hq hb hb' ht c hc with ⟨v,hv⟩|hs
    · exact ⟨some v,hinj (by rw [hpart,hv]; rfl)⟩
    · exact ⟨none,hinj (by rw [hpart,hs]; rfl)⟩
  constructor
  · intro c hc
    obtain ⟨a,rfl⟩ := hc
    obtain ⟨p,hp⟩ := owner_every_part a
    have hd := hf.2.1 p
    have hmem : p ∈ pointColumn m (part a) := by simp [pointColumn,hpart,partition_owns,hp]
    rw [Finset.sum_eq_single (part a)] at hd
    · simpa [hmem] using hd
    · intro b _ hba
      by_cases hb : 0 < z b
      · obtain ⟨a',rfl⟩ := hh b hb
        have hN : p ∉ pointColumn m (part a') := by
          intro h
          have HE : owner p = a' := by simpa [pointColumn,hpart,partition_owns] using h
          exact hba (by rw [← HE,hp])
        simp [hN]
      · have hb' : z b = 0 := by linarith [hf.1 b]
        simp [hb']
    · simp
  · intro c hc
    by_cases hz : 0 < z c
    · exact (hc (hh c hz)).elim
    · linarith [hf.1 c]

end
end TIR2.Amigo05.V70
