import CP07V99Cross

namespace TIR2.CP07.V99

def slotBits : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _+1, f => Nat.bit (f 0) (slotBits fun i => f i.succ)

theorem slotBits_val {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (slotBits f).testBit i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (ih _ _)

theorem slotBits_bound {n : Nat} (f : Fin n → Bool) : slotBits f < 2 ^ n := by
  induction n with
  | zero => change 0 < 2 ^ 0; decide
  | succ n ih =>
    rw [slotBits,Nat.bit_val,pow_succ]
    have h := ih (fun i => f i.succ)
    have h2 : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
    omega

theorem slotBits_injective {n : Nat} : Function.Injective (@slotBits n) := by
  intro f g h
  funext i
  rw [← slotBits_val f i,h,slotBits_val]

theorem slotBits_roundtrip {n x : Nat} (h : x < 2^n) :
    slotBits (fun i : Fin n => x.testBit i) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact slotBits_val _ ⟨i,hi⟩
  · have hh : 2^n ≤ 2^i := pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (by omega)
    rw [Nat.testBit_lt_two_pow ((slotBits_bound _).trans_le hh),
      Nat.testBit_lt_two_pow (h.trans_le hh)]

theorem slotBits_subset {n : Nat} (f g : Fin n → Bool) :
    submask (slotBits f) (slotBits g) = true ↔ ∀ i, f i = true → g i = true := by
  rw [submask_iff]
  constructor
  · intro h i hi
    rw [← slotBits_val g i]
    exact h i (by rwa [slotBits_val f i])
  · intro h i hi
    by_cases hn : i < n
    · let j : Fin n := ⟨i,hn⟩
      change (slotBits g).testBit j = true
      rw [slotBits_val]
      apply h
      rwa [← slotBits_val f j]
    · have hh : 2^n ≤ 2^i := pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (by omega)
      rw [Nat.testBit_lt_two_pow ((slotBits_bound f).trans_le hh)] at hi
      contradiction

/-- Kernel search and subset minimality commute with any exact slot encoding.
This lemma requires equality of the kernel catalogues, not just soundness
of one inclusion. -/
theorem slotBits_minimal {n : Nat} (K : (Fin n → Bool) → Prop) (xs : List Nat)
    (hx : ∀ x, x ∈ xs ↔ ∃ f, K f ∧ slotBits f = x) (g : Fin n → Bool) :
    slotBits g ∈ minimalMasks xs ↔
      K g ∧ ∀ f, K f → (∀ i, f i = true → g i = true) → f = g := by
  rw [mem_minimalMasks]
  constructor
  · rintro ⟨hm,hmin⟩
    obtain ⟨f,hf,he⟩ := (hx _).mp hm
    have H := slotBits_injective he
    subst f
    refine ⟨hf,fun f hf hs => slotBits_injective ?_⟩
    exact hmin _ ((hx _).mpr ⟨f,hf,rfl⟩) ((slotBits_subset f g).mpr hs)
  · rintro ⟨hg,hmin⟩
    refine ⟨(hx _).mpr ⟨g,hg,rfl⟩,fun x hx' hsub => ?_⟩
    obtain ⟨f,hf,rfl⟩ := (hx _).mp hx'
    rw [hmin f hf ((slotBits_subset f g).mp hsub)]

#print axioms slotBits_minimal
end TIR2.CP07.V99
