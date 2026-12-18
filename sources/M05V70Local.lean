import M04TopoRates
open scoped BigOperators
namespace TIR2.Amigo05.V70

/-- Label the three corners by the edge they omit. -/
abbrev Mask := Bool × Bool × Bool × Bool


-- Write the operations explicitly as an XOR of the star and the two
-- corners that contain the indicated edge.
def flags (m : Mask) : Bool × Bool × Bool :=
  ((m.2.1 != m.2.2.1) != m.2.2.2,
   (m.1 != m.2.2.1) != m.2.2.2,
   (m.1 != m.2.1) != m.2.2.2)

def k (m : Mask) : Nat := m.1.toNat + m.2.1.toNat + m.2.2.1.toNat
def s (m : Mask) : Nat := m.2.2.2.toNat
def t (m : Mask) : Nat := (flags m).1.toNat + (flags m).2.1.toNat + (flags m).2.2.toNat

def pointStar (r : ℚ) : ℚ := 1/4-r/2
def oddMult (r : ℚ) : ℚ := 1/12-r/2
def localPrice (r : ℚ) (m : Mask) : ℚ :=
  (k m:ℚ)/3 + pointStar r * (s m:ℚ) - oddMult r * (t m:ℚ)

def priceByDegree (r : ℚ) (d : Nat) : ℚ :=
  if d = 0 then 0 else if d = 1 then 1/2 else if d = 2 then 1/6+r else r

def lowMask (m : Mask) : Bool :=
  if t m = 0 then k m == 0 else
    if t m = 3 then k m == 0 else k m == 1

def zeroMask : Mask := (false,false,false,false)
def cornerTrio : Mask := (true,true,true,false)
def starMask : Mask := (false,false,false,true)

theorem star_parity (m : Mask) : s m = t m % 2 := by
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;> decide

theorem flag_bound (m : Mask) : t m ≤ 3 := by
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;> decide

theorem zero_flags_masks (m : Mask) : t m = 0 ↔ m = zeroMask ∨ m = cornerTrio := by
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;> decide

/-- Symbolic certificate for all sixteen local masks, for all rational r. -/
theorem mask_price_exact (r : ℚ) (m : Mask) :
    localPrice r m = priceByDegree r (t m) +
      (if lowMask m then 0 else if t m = 0 ∨ t m = 3 then 1 else 1/3) := by
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;>
    norm_num [localPrice,pointStar,oddMult,priceByDegree,lowMask,k,s,t,flags] <;> ring

theorem local_lower (r : ℚ) (m : Mask) : priceByDegree r (t m) ≤ localPrice r m := by
  rw [mask_price_exact]
  split_ifs <;> linarith

theorem local_lower_eq_iff (r : ℚ) (m : Mask) :
    localPrice r m = priceByDegree r (t m) ↔ lowMask m = true := by
  rw [mask_price_exact]
  cases h : lowMask m <;> simp [h] <;> split_ifs <;> norm_num

theorem local_nonneg (r : ℚ) (hr : 0 ≤ r) (m : Mask) : 0 ≤ localPrice r m := by
  apply le_trans _ (local_lower r m)
  unfold priceByDegree
  split_ifs <;> linarith

theorem positive_nonempty (r : ℚ) (hr : 0 < r) (m : Mask) (hm : m ≠ zeroMask) :
    0 < localPrice r m := by
  by_cases ht : t m = 0
  · rcases (zero_flags_masks m).mp ht with h|h
    · exact (hm h).elim
    · simp [h,localPrice,pointStar,oddMult,cornerTrio,k,s,t,flags]
  · apply lt_of_lt_of_le _ (local_lower r m)
    unfold priceByDegree
    split_ifs <;> linarith

theorem local_dual_rhs (r : ℚ) : 1 + pointStar r - 3 * oddMult r = 1+r := by
  unfold pointStar oddMult
  ring

theorem odd_mult_nonnegative (r : ℚ) (hr : r ≤ 1/6) : 0 ≤ oddMult r := by
  unfold oddMult
  linarith

theorem odd_mult_positive (r : ℚ) (hr : r < 1/6) : 0 < oddMult r := by
  unfold oddMult
  linarith

def localY (m : Mask) : ℤ := 3 * (s m:ℤ) - (t m:ℤ)

theorem local_exposure (m : Mask) :
    (t m = 0 ∨ t m = 3 → localY m = 0) ∧
    (t m = 1 → localY m = 2) ∧ (t m = 2 → localY m = -2) := by
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;> decide

theorem exact_flag_minimizer (m n : Mask) (h : flags m = flags n)
    (hm : lowMask m = true) (hn : lowMask n = true) : m = n := by
  obtain ⟨a,b,c,u⟩ := m
  obtain ⟨a',b',c',u'⟩ := n
  cases a <;> cases b <;> cases c <;> cases u <;>
    cases a' <;> cases b' <;> cases c' <;> cases u' <;>
    simp_all [lowMask,k,t,flags]

theorem price_shift (r : ℚ) (d : Nat) (hd : 0 < d) (hd₃ : d ≤ 3) :
    priceByDegree r d = TIR2.Amigo04.Topology.degreePrice r d + 1 - (d:ℚ)/2 := by
  interval_cases d <;> norm_num [priceByDegree,TIR2.Amigo04.Topology.degreePrice] <;> ring

theorem price_deleting_one (r : ℚ) (hr : 0 ≤ r) (d : Nat)
    (hd : 1 ≤ d) (hmax : d ≤ 3) :
    priceByDegree r (d-1) - priceByDegree r d ≤ 1/3 := by
  interval_cases d <;> norm_num [priceByDegree] <;> linarith

end TIR2.Amigo05.V70
