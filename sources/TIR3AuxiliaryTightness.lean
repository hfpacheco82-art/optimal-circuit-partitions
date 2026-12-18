import AM13LiteralLP

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11
namespace TIR3.AuxiliaryTightness

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E} {s t : V} {q : E}

/-- A saturated auxiliary opening forces every minority incidence to
be tight, and forces equality for every positively weighted mask.
The indices remain the original columns: no assumption that they
are minimal circuits at the auxiliary opening is needed. -/
theorem transport (ell : Labels G s t q) (hst : s ≠ t) (he : G.ends q = {s,t})
    (o : BipolarData (incidence ell hst he))
    (hl : o.minorityDown s = true) (hr : o.minorityDown t = false)
    (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (hne : ∀ i, (C i).Nonempty)
    (closed : ∀ i (e : E), ∑ p ∈ C i, signature (toLabelling ell) p e = 0)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v, 1 ≤ ∑ i, z i * (flag (maskSubset (C i) v) 0 : ℝ))
    (haux : ∑ i, z i * (flag (maskSubset (C i) s) 0 : ℝ) = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1) :
    (∀ v, (∑ i, z i * (flag (maskSubset (C i) v) 0 : ℝ)) = 1) ∧
    (∀ i, 0 < z i →
      (∑ v, (price (maskSubset (C i) v) : ℝ)) = 4 - 4 * (flag (maskSubset (C i) s) 0 : ℝ)) := by
  classical
  let m (i : I) := maskSubset (C i)
  have nonempty (i : I) : ∃ v, m i v ≠ 0 := by
    obtain ⟨⟨v,j⟩,hp⟩ := hne i
    refine ⟨v,fun h => ?_⟩
    have H := bit_maskSubset (C i) v j
    change bit (m i v) j.val = _ at H
    rw [h,show bit 0 j.val = 0 from by simp [bit],if_pos hp] at H
    contradiction
  have shape (i : I) : coherent (B := incidence ell hst he) (m i) :=
    coherent_mask_of_open ell hst he (C i) (fun e => closed i e.val)
  have hD (v : V) (j : Fin 4) : (∑ i, z i * (bit (m i v) j.val : ℝ)) = 1 := by
    simpa only [m,bit_maskSubset,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hcov (v,j)
  have hbal (i : I) : flag (m i s) 0 = flag (m i t) 0 := by
    let a := fromPointSet (C i)
    have A := flag_half_eq ell (C i) s 0
    have B := flag_half_eq ell (C i) t 0
    rw [ell.port_left] at A
    rw [ell.port_right] at B
    have H := closed_row (toLabelling ell) q hst he a
    unfold halfAt at H
    rw [show toPointSet a = C i from pointSetEquiv.right_inv _] at H
    rw [closed i q,← A,← B] at H
    have hbit : ∀ (x y : Fin 16), (0 : ZMod 2) = (flag x 0 : ZMod 2) + (flag y 0 : ZMod 2) →
        flag x 0 = flag y 0 := by decide
    exact hbit _ _ H
  have hs : ∑ i, z i * alpha (B := incidence ell hst he) m i = 1 := haux
  have ht : ∑ i, z i * beta (B := incidence ell hst he) m i = 1 := by
    change (∑ i, z i * (flag (m i t) 0 : ℝ)) = 1
    simp_rw [← hbal]
    exact haux
  obtain ⟨H,K⟩ := (upper_saturation (B := incidence ell hst he) m z hD hz
    (fun v => sub_nonneg.mpr (hodd v))
    (circuitSlack_nonnegative m o hl hr shape nonempty) hs ht).mp opt
  refine ⟨fun v => sub_eq_zero.mp (H v),fun i hi => ?_⟩
  have hiK := K i hi
  change (∑ v, (price (m i v) : ℝ)) - 4 + 2 * (flag (m i s) 0 : ℝ) +
    2 * (flag (m i t) 0 : ℝ) = 0 at hiK
  rw [← hbal i] at hiK
  change (∑ v, (price (m i v) : ℝ)) = 4 - 4 * (flag (m i s) 0 : ℝ)
  linarith

end TIR3.AuxiliaryTightness

#print axioms TIR3.AuxiliaryTightness.transport
