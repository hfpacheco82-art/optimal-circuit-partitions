import M08V87Tight
import M08V87MaskEncoding

open scoped BigOperators
namespace TIR2.V87

section
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable {B : OpenIncidences V}

/-- Criterion directly applicable to a partition of the literal occurrences. -/
structure RawPartition (B : OpenIncidences V) (C : Type*) [Fintype C] where
  mask : C → V → Fin 16
  through : C
  count : Fintype.card C = Fintype.card V + 1
  nonempty : ∀ c, ∃ v, mask c v ≠ 0
  matchEdge : ∀ c, coherent (B := B) (mask c)
  matchPort : ∀ c, c ≠ through → closed (mask c) B
  cover : ∀ v (i : Fin 4), ∑ c, bit (mask c v) i.val = 1

namespace RawPartition
variable (P : RawPartition B C)

theorem rowCount (v : V) (i : Fin 3) :
    1 ≤ ∑ c, flag (P.mask c v) i := by
  have H (c : C) := flag_count (P.mask c v) i
  have HE := Finset.sum_congr (rfl : (Finset.univ : Finset C) = Finset.univ) (fun (c : C) _ => H c)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm] at HE
  simp_rw [P.cover] at HE
  have hc : (Finset.univ.filter (fun j : Fin 4 => j.val ≠ i.val)).card = 3 := by fin_cases i <;> decide
  simp [hc] at HE
  omega

private theorem price_balance :
    ∀ m : Fin 16, price m + flag m 0 = (∑ j : Fin 4, bit m j.val) + bit m 0 := by decide

private theorem price_closed_lower (o : BipolarData B) (c : C) (hc : c ≠ P.through) :
    4 ≤ ∑ v, price (P.mask c v) :=
  closed_price_lower o _ (P.matchEdge c) (P.matchPort c hc) (P.nonempty c)

private theorem full_balance (v : V) :
    (∑ c, price (P.mask c v)) + ∑ c, flag (P.mask c v) 0 = 5 := by
  have H (c : C) := price_balance (P.mask c v)
  have HE := Finset.sum_congr (rfl : (Finset.univ : Finset C) = Finset.univ) (fun (c : C) _ => H c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,Finset.sum_comm (f := fun c (j : Fin 4) => bit (P.mask c v) j.val)] at HE
  simp only [P.cover,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at HE
  rw [show (0 : ℕ) = (0 : Fin 4).val by decide,P.cover] at HE
  exact HE

theorem tight_and_minor (o : BipolarData B) :
    (∀ c, c ≠ P.through → ∑ v, price (P.mask c v) = 4) ∧
    (∑ v, price (P.mask P.through v) = 0) ∧
    (∀ v, (∑ c, flag (P.mask c v) 0) = 1) := by
  let T (c : C) := ∑ v, price (P.mask c v)
  let L (c : C) : ℕ := if c = P.through then 0 else 4
  have hL (c : C) : L c ≤ T c := by
    by_cases h : c = P.through
    · simp [L,h]
    · simpa [L,T,h] using P.price_closed_lower o c h
  have sumL : ∑ c, L c = 4 * Fintype.card V := by
    classical
    have H (c : C) : L c = if c ≠ P.through then 4 else 0 := by
      by_cases h : c = P.through <;> simp [L,h]
    simp_rw [H]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    rw [show (Finset.univ.filter (fun x : C => ¬x = P.through)) =
      Finset.univ.erase P.through by ext; simp [Finset.mem_erase]]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,P.count]
    simp [Nat.mul_comm]
  have sumT : ∑ c, T c = 4 * Fintype.card V := by
    have hu : ∑ c, T c ≤ 4 * Fintype.card V := by
      unfold T
      rw [Finset.sum_comm]
      calc
        (∑ v, ∑ c, price (P.mask c v)) ≤ ∑ _v : V, 4 :=
          Finset.sum_le_sum (by intro v _; have H := P.full_balance v; have I := P.rowCount v 0; omega)
        _ = _ := by simp [Nat.mul_comm]
    have hl := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => hL c)
    rw [sumL] at hl
    exact le_antisymm hu hl
  have pointwise (c : C) : T c = L c := by
    refine le_antisymm (le_of_not_gt (fun hlt => ?_)) (hL c)
    have H := Finset.sum_lt_sum (s := (Finset.univ : Finset C)) (fun c _ => hL c)
      ⟨c,Finset.mem_univ _,hlt⟩
    rw [sumT,sumL] at H
    exact (lt_irrefl _) H
  refine ⟨fun c hc => by simpa [T,L,hc] using pointwise c, by simpa [T,L] using pointwise P.through,?_⟩
  have sumsOut : ∑ v, (∑ c, price (P.mask c v)) = 4 * Fintype.card V := by
    rw [Finset.sum_comm]
    exact sumT
  intro v
  have hbound (u : V) : (∑ c, price (P.mask c u)) ≤ 4 := by
    have H := P.full_balance u
    have I := P.rowCount u 0
    omega
  have hnot : ¬ (∑ c : C, price (P.mask c v)) < 4 := by
    intro hstrict
    have H' := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
      (g := fun _ => 4) (f := fun v => ∑ c : C, price (P.mask c v))
      (fun u _ => hbound u) ⟨v,Finset.mem_univ _,hstrict⟩
    dsimp only at H'
    rw [sumsOut] at H'
    simpa [Nat.mul_comm] using H'
  have H := P.full_balance v
  have hz := P.rowCount v 0
  omega

end RawPartition
end
end TIR2.V87
