import TIR3LocalMassBridge

open scoped BigOperators
open TIR2.V87 OpenIncidences TIR3.LocalMassBridge

namespace TIR3.LocalAllowed
variable {V : Type*} {B : OpenIncidences V}

private theorem eqFlagZero : ∀ (m : Fin 16) (i : Fin 3), flag m i ≠ 1 → flag m i = 0 := by decide
private theorem unflagged_zero_or_trio : ∀ m : Fin 16, ¬ hasFlag m → m = 0 ∨ m = 7 := by decide
private theorem endpoint_cost_ge : ∀ m : Fin 16, endpoint m → 2 ≤ price m := by decide

private lemma mate_of_closed_flag (m : V → Fin 16) (hc : closed m B)
    {v i} (hf : flag (m v) i = 1) : ∃ w j, B.mate v i w j := by
  classical
  by_contra hn
  obtain ⟨rfl,hp⟩ := (B.ports v i).mp hn
  rcases hp with h|h
  · rw [h,hc.1] at hf
    omega
  · rw [h,hc.2] at hf
    omega

private lemma endpoint_of_all_lt (o : BipolarData B) (m : V → Fin 16) {v : V}
    (hc : closed m B) (hex : hasFlag (m v))
    (hLt : ∀ {i w j}, B.mate v i w j → flag (m v) i = 1 → o.rank w < o.rank v) :
    endpoint (m v) := by
  have orient (i : Fin 3) (hne : flag (m v) i = 1) :
      (if i = 0 then o.minorityDown v else !(o.minorityDown v)) = true := by
    obtain ⟨w,j,hm⟩ := mate_of_closed_flag m hc hne
    exact (o.orientation hm).mp (hLt hm hne)
  cases hv : o.minorityDown v
  · have h0 : flag (m v) 0 = 0 := by
      apply eqFlagZero
      intro hh
      simpa [hv] using orient 0 hh
    left
    refine ⟨h0,?_⟩
    obtain ⟨i,hi⟩ := hex
    fin_cases i
    · change flag (m v) 0 = 1 at hi
      omega
    · exact .inl hi
    · exact .inr hi
  · have hg (i : Fin 3) (hi : i ≠ 0) : flag (m v) i = 0 := by
      apply eqFlagZero
      intro hh
      simpa [hi,hv] using orient i hh
    have h1 := hg 1 (by decide)
    have h2 := hg 2 (by decide)
    right
    refine ⟨?_,h1,h2⟩
    obtain ⟨i,hi⟩ := hex
    fin_cases i
    · exact hi
    · change flag (m v) 1 = 1 at hi
      omega
    · change flag (m v) 2 = 1 at hi
      omega

variable [Fintype V] [DecidableEq V]

private theorem price_zero_allowed : ∀ k : Fin 16, price k = 0 → allowed k := by decide
private theorem cheap_allowed : ∀ k : Fin 16, price k ≤ 4 → flag k 0 = 0 →
    ¬ allowed k → price k = 4 ∧ hasFlag k := by decide

/-- At the left endpoint of an auxiliary opening, the eight nonzero
masks are forced by charge equality. A forbidden charge-four mask with
a closed opening would incur additional charge at the last active vertex. -/
theorem allowed_at_tight_port (o : BipolarData B) (hl : o.minorityDown B.left = true)
    (m : V → Fin 16) (coh : coherent (B := B) m)
    (bal : flag (m B.left) 0 = flag (m B.right) 0)
    (cost : (∑ v, price (m v)) + 4 * flag (m B.left) 0 = 4) :
    allowed (m B.left) := by
  classical
  have pbound (u : V) : price (m u) ≤ ∑ v, price (m v) :=
    Finset.single_le_sum (f := fun a => price (m a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  by_cases h : flag (m B.left) 0 = 1
  · have H := pbound B.left
    exact price_zero_allowed _ (by omega)
  · have hzero := eqFlagZero _ _ h
    have hc : closed m B := ⟨hzero,bal.symm.trans hzero⟩
    by_contra hn
    obtain ⟨priced,active⟩ := cheap_allowed (m B.left) (by have H := pbound B.left; omega) hzero hn
    let S := Finset.univ.filter (fun v => hasFlag (m v))
    have memS (v : V) : v ∈ S ↔ hasFlag (m v) := by simp [S]
    obtain ⟨q,hq,maxq⟩ := Finset.exists_max_image S o.rank ⟨B.left,(memS _).mpr active⟩
    have paid : 2 ≤ price (m q) := endpoint_cost_ge _ (endpoint_of_all_lt o m hc ((memS q).mp hq) (by
      intro i w j hmate hf
      have hw : w ∈ S := (memS w).mpr ⟨j, (coh hmate).symm.trans hf⟩
      have hne : o.rank w ≠ o.rank q := fun he => B.loopless (o.order he ▸ hmate)
      exact lt_of_le_of_ne (maxq w hw) hne))
    have ne : B.left ≠ q := by
      obtain ⟨j,hj⟩ := active
      obtain ⟨u,i,hm⟩ := mate_of_closed_flag m hc hj
      have hu : u ∈ S := (memS u).mpr ⟨i,(coh hm).symm.trans hj⟩
      have j0 : j ≠ 0 := fun h => by rw [h,hzero] at hj; contradiction
      have nlt : ¬ o.rank u < o.rank B.left := by
        intro lt
        simpa [j0,hl] using (o.orientation hm).mp lt
      have neq : o.rank u ≠ o.rank B.left := fun he => B.loopless (o.order he ▸ hm)
      intro eq
      exact neq (le_antisymm ((eq.symm ▸ maxq u hu)) (Nat.le_of_not_gt nlt))
    have pair := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({B.left,q} : Finset V) ⊆ Finset.univ from Finset.subset_univ _)
      (fun a _ _ => Nat.zero_le (price (m a)))
    rw [Finset.sum_pair ne] at pair
    omega

end TIR3.LocalAllowed

#print axioms TIR3.LocalAllowed.allowed_at_tight_port
