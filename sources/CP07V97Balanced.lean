import CP07V97Spectrum

open scoped BigOperators
namespace CP07V97
noncomputable section

/-- Above a binary basis select any half of the summands to receive sign +1.
The SAME split works simultaneously for every column. -/
theorem balanced_row {I J : Type*} [DecidableEq I] (B : I → J → Bool)
    (s : Finset I) (r : ℕ) (hs : s.card ≤ r) :
    ∃ t ⊆ s, t.card = (s.card+1)/2 ∧
      ∀ j, let d : ℤ := (∑ i ∈ t, if B i j then (1:ℤ) else 0) -
                            (∑ i ∈ s \ t, if B i j then (1:ℤ) else 0)
           |d| ≤ ((r+1)/2 : ℕ) ∧
           (d : ZMod 2) = ∑ i ∈ s, if B i j then (1 : ZMod 2) else 0 := by
  classical
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq (s := s)
    (show (s.card+1)/2 ≤ s.card by omega)
  refine ⟨t,ht,htc,fun j => ?_⟩
  let p := (t.filter (fun i => B i j = true)).card
  let q := ((s \ t).filter (fun i => B i j = true)).card
  have hp : p ≤ (s.card+1)/2 := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
  have hq : q ≤ s.card/2 := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Finset.card_sdiff ht]
    omega
  have F (x : Finset I) (K : Type) [AddCommMonoidWithOne K] :
      (∑ i ∈ x, if B i j then (1 : K) else 0) =
        ((x.filter (fun i => B i j = true)).card : K) := Finset.sum_boole _ _
  dsimp only
  constructor
  · rw [F t ℤ,F (s \ t) ℤ]
    exact balanced_entry _ _ _ _ hs hp hq
  · push_cast
    have hneg (z : ZMod 2) : -z = z := by fin_cases z <;> decide
    rw [sub_eq_add_neg, hneg]
    rw [add_comm, Finset.sum_sdiff ht]

end
end CP07V97
