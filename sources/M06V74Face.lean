import M05V72Obstruction

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
namespace M06.V74

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) {r : V → ℝ} (D : OptimalData G r)

theorem port_has_second_end (v : V) (i : Fin 3) :
    ∃ w j, w ≠ v ∧ D.sels w j = D.sels v i ∧ w ∈ G.ends (D.sels v i) := by
  let e := D.sels v i
  have hv : v ∈ G.ends e := (mem_ports G v e).mp (D.memPort v i)
  have hc : ((G.ends e).erase v).card = 1 := by rw [Finset.card_erase_of_mem hv,G.loopless]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.ends e).erase v).card)
  obtain ⟨hn, hw⟩ := Finset.mem_erase.mp hw
  obtain ⟨j,hj⟩ := D.ontoPort w e ((mem_ports G w e).mpr hw)
  exact ⟨w,j,hn,hj,hw⟩

/-- The selected edge variable must be common to its two occurrences.
`OptimalData.shared` alone only propagates δ and does not identify a given edge. -/
theorem unit_selectors_of_independent_maxima
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : 6 ≤ Fintype.card V)
    (consistent : ∀ v i w j, D.sels v i = D.sels w j →
       (D.localFace v).T i = (D.localFace w).T j)
    (independent : ¬ Canonical G D →
      ∀ e v w, v ≠ w → v ∈ G.ends e → w ∈ G.ends e →
      r v = 1/6 → r w = 1/6 → False) :
    ∀ v i, (D.localFace v).T i = 1 := by
  by_cases hcan : Canonical G D
  · exact fun v i => ((hcan.1 v).2 i).2
  have hnn : Fintype.card V ≠ 6 := fun h6 => hcan (canonical_six G D hr cap total budget h6)
  intro v i
  by_cases hv : r v < 1/6
  · have h := interior_excess (D.localFace v) (r v) (D.comp v) hv i
    unfold excess at h
    linarith
  obtain ⟨w,j,hw,hj,he⟩ := port_has_second_end G D v i
  have hport : v ∈ G.ends (D.sels v i) := (mem_ports G v _).mp (D.memPort v i)
  have hout : r w < 1/6 := by
    by_contra! h
    exact independent hcan _ v w hw.symm hport he (by linarith [cap v]) (by linarith [cap w])
  have hex := interior_excess (D.localFace w) (r w) (D.comp w) hout j
  unfold excess at hex
  linarith [consistent w j v i hj]

theorem independently_saturated_of_local_price
    (hr : ∀ v, 0 < r v)
    (pointwise : ∀ v, 2 * r v + (∑ e ∈ ports G v, ∑ u ∈ (G.ends e).erase v, r u) ≤ 1/2) :
    ∀ e v w, v ≠ w → v ∈ G.ends e → w ∈ G.ends e →
      r v = 1/6 → r w = 1/6 → False := by
  intro e v w hne hv hw hvw hww
  have ep : e ∈ ports G v := (mem_ports G v e).mpr hv
  have hp := G.cubic v
  change (ports G v).card = 3 at hp
  have hP : ((ports G v).erase e).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ep,hp]
    decide)
  have inner (f : E) (hf : f ∈ ports G v) :
      0 < ∑ u ∈ (G.ends f).erase v, r u := by
    have hc : ((G.ends f).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem ((mem_ports G v f).mp hf), G.loopless]
    exact Finset.sum_pos (fun u _ => hr u) (Finset.card_pos.mp (by omega))
  have hrest := Finset.sum_pos (s := (ports G v).erase e)
    (fun f hf => inner f (Finset.mem_of_mem_erase hf)) hP
  have hsub : r w ≤ ∑ u ∈ (G.ends e).erase v, r u :=
    Finset.single_le_sum (f := r) (fun u _ => (hr u).le) (Finset.mem_erase.mpr ⟨hne.symm,hw⟩)
  have hsum := Finset.sum_erase_add (f := fun f => ∑ u ∈ (G.ends f).erase v, r u) (ports G v) ep
  linarith [pointwise v]

theorem equations_of_unit_selectors (unit : ∀ v i, (D.localFace v).T i = 1) (v : V) :
    (D.localFace v).l = 1 - 2*delta (D.localFace v) ∧ (D.localFace v).q = 1 ∧
    ∀ i, excess (D.localFace v) i = 0 ∧
      (D.localFace v).d i = delta (D.localFace v) ∧
      (D.localFace v).b i = delta (D.localFace v) := by
  have h (i : Fin 3) : excess (D.localFace v) i = 0 := by simp [excess,unit]
  exact ⟨by simp [l_eq,h],by simp [q_eq,h],fun i => ⟨h i,by simp [d_eq_delta_excess,h],by simp [b_eq,h]⟩⟩

end M06.V74
