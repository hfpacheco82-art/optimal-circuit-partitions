import M06V74Face
import M06V73Optimal

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
namespace M06.V74

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) {r : V → ℝ} (D : OptimalData G r)

/-- v74.2 without the strict interior hypothesis on r. The only required edge
compatibility is that the two local reads are reads of the same interface. -/
theorem unit_selectors_of_positive_budget
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : 6 ≤ Fintype.card V)
    (consistent : ∀ v i w j, D.sels v i = D.sels w j →
       (D.localFace v).T i = (D.localFace w).T j) :
    ∀ v i, (D.localFace v).T i = 1 := by
  apply unit_selectors_of_independent_maxima G D hr cap total budget hn consistent
  intro hncan
  have hh : Fintype.card V ≠ 6 :=
    fun h => hncan (canonical_six G D hr cap total budget h)
  exact independently_saturated_of_local_price G hr
    (M06.V73.local_noncanonical_price G D hr cap total budget (by omega) hncan)

theorem unit_face_const_delta
    (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : 6 ≤ Fintype.card V)
    (consistent : ∀ v i w j, D.sels v i = D.sels w j →
       (D.localFace v).T i = (D.localFace w).T j) :
    ∃ δ : ℝ, 0 ≤ δ ∧ (∀ v, (D.localFace v).l = 1 - 2*δ ∧ (D.localFace v).q = 1 ∧
      ∀ i, excess (D.localFace v) i = 0 ∧
      (D.localFace v).d i = δ ∧ (D.localFace v).b i = δ) ∧
      (∀ v, (∑ S ∈ D.fam.filter (fun S => v ∈ S), D.x S) = 1) ∧
      (∀ v i, (∑ S ∈ D.fam.filter (fun S => v ∈ S ∧ D.sels v i ∈ cut G S), D.x S) = δ) := by
  have hunit := unit_selectors_of_positive_budget G D hr cap total budget hn consistent
  have hloc := equations_of_unit_selectors G D hunit
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let δ := delta (D.localFace v0)
  have hc (v : V) : delta (D.localFace v) = δ :=
    const_delta D.localFace D.adj D.shared D.connected v v0
  have hs : ∀ v, (D.localFace v).l = 1 - 2*δ ∧ (D.localFace v).q = 1 ∧
      ∀ i, excess (D.localFace v) i = 0 ∧
      (D.localFace v).d i = δ ∧ (D.localFace v).b i = δ := by
    intro v
    simpa only [hc v] using hloc v
  refine ⟨δ,?_,hs,fun v => (D.coverEq v).symm.trans (hs v).2.1,fun v i =>
    (D.cross v i).symm.trans ((hs v).2.2 i).2.2⟩
  have he := ((hs v0).2.2 0).1
  exact delta_nonneg_of_zero_excess (D.localFace v0) 0 he

end M06.V74
