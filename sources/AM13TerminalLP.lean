import M08V87BipolarLabels
import M08V87MaskEncoding

open scoped BigOperators
namespace TIR2.V87.AM13
open TIR2.V87
open OpenIncidences

variable {V : Type*} [Fintype V] [DecidableEq V] {B : OpenIncidences V}

private theorem flag_le_one : ∀ (m : Fin 16) (i : Fin 3), flag m i ≤ 1 := by decide
private theorem unflagged_zero_or_trio : ∀ m : Fin 16, ¬ hasFlag m → m = 0 ∨ m = 7 := by decide
private theorem endpoint_cost_ge : ∀ m : Fin 16, endpoint m → 2 ≤ price m := by decide
private theorem price_add_flag : ∀ m : Fin 16,
    price m + flag m 0 = (∑ j : Fin 4, bit m j.val) + bit m 0 := by decide

private def down (o : BipolarData B) (v : V) (i : Fin 3) : Bool :=
  if i = 0 then o.minorityDown v else !(o.minorityDown v)

private theorem endpointSame (o : BipolarData B) (m : V → Fin 16) (v : V) (b : Bool)
    (hv : hasFlag (m v)) (hb : ∀ i, flag (m v) i = 1 → down o v i = b) :
    endpoint (m v) := by
  have H (i : Fin 3) (hn : down o v i ≠ b) : flag (m v) i = 0 := by
    have := flag_le_one (m v) i
    have hh : flag (m v) i ≠ 1 := fun h => hn (hb i h)
    omega
  cases hd : o.minorityDown v <;> cases b
  · have h1 := H 1 (by simp [down,hd])
    have h2 := H 2 (by simp [down,hd])
    right
    obtain ⟨i,hi⟩ := hv
    fin_cases i
    · exact ⟨hi,h1,h2⟩
    · change flag (m v) 1 = 1 at hi
      omega
    · change flag (m v) 2 = 1 at hi
      omega
  · have h0 := H 0 (by simp [down,hd])
    left
    obtain ⟨i,hi⟩ := hv
    fin_cases i
    · change flag (m v) 0 = 1 at hi
      omega
    · exact ⟨h0,.inl hi⟩
    · exact ⟨h0,.inr hi⟩
  · have h0 := H 0 (by simp [down,hd])
    left
    obtain ⟨i,hi⟩ := hv
    fin_cases i
    · change flag (m v) 0 = 1 at hi
      omega
    · exact ⟨h0,.inl hi⟩
    · exact ⟨h0,.inr hi⟩
  · have h1 := H 1 (by simp [down,hd])
    have h2 := H 2 (by simp [down,hd])
    right
    obtain ⟨i,hi⟩ := hv
    fin_cases i
    · exact ⟨hi,h1,h2⟩
    · change flag (m v) 1 = 1 at hi
      omega
    · change flag (m v) 2 = 1 at hi
      omega

/-- Literal charge bound including unilateral relations, by the first/last active vertex. -/
theorem two_terminal_charge (o : BipolarData B)
    (leftDown : o.minorityDown B.left = true) (rightUp : o.minorityDown B.right = false)
    (m : V → Fin 16) (hshape : coherent (B := B) m) (hne : ∃ v, m v ≠ 0) :
    4 ≤ (∑ v, price (m v)) + 2 * flag (m B.left) 0 + 2 * flag (m B.right) 0 := by
  classical
  by_cases L : flag (m B.left) 0 = 0
  · by_cases R : flag (m B.right) 0 = 0
    · have h := closed_price_lower o m hshape ⟨L,R⟩ hne
      omega
    · have hR : flag (m B.right) 0 = 1 := by
        have := flag_le_one (m B.right) 0
        omega
      let S : Finset V := Finset.univ.filter (fun v => hasFlag (m v))
      have memS (v : V) : v ∈ S ↔ hasFlag (m v) := by simp [S]
      have hS : S.Nonempty := ⟨B.right,(memS _).mpr ⟨0,hR⟩⟩
      obtain ⟨v,hv,hfirst⟩ := Finset.exists_min_image S o.rank hS
      have hp := endpointSame o m v false ((memS v).mp hv) (by
        intro i hi
        by_cases H : ∃ w j, B.mate v i w j
        · obtain ⟨w,j,hm⟩ := H
          have hw := (memS w).mpr ⟨j,(hshape hm).symm.trans hi⟩
          cases hh : down o v i
          · rfl
          · exact False.elim ((not_lt_of_ge (hfirst w hw)) ((o.orientation hm).mpr hh))
        · obtain ⟨rfl,he⟩ := (B.ports v i).mp H
          rcases he with rfl|rfl
          · rw [L] at hi; contradiction
          · simp [down,rightUp])
      have hz := endpoint_cost_ge _ hp
      have hsum : price (m v) ≤ ∑ v, price (m v) :=
        Finset.single_le_sum (f := fun a => price (m a)) (fun a _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
  · have hL : flag (m B.left) 0 = 1 := by
      have := flag_le_one (m B.left) 0
      omega
    by_cases R : flag (m B.right) 0 = 0
    · let S : Finset V := Finset.univ.filter (fun v => hasFlag (m v))
      have memS (v : V) : v ∈ S ↔ hasFlag (m v) := by simp [S]
      have hS : S.Nonempty := ⟨B.left,(memS _).mpr ⟨0,hL⟩⟩
      obtain ⟨v,hv,hlast⟩ := Finset.exists_max_image S o.rank hS
      have hp := endpointSame o m v true ((memS v).mp hv) (by
        intro i hi
        by_cases H : ∃ w j, B.mate v i w j
        · obtain ⟨w,j,hm⟩ := H
          have hw := (memS w).mpr ⟨j,(hshape hm).symm.trans hi⟩
          have hne : o.rank w ≠ o.rank v := fun h => B.loopless (o.order h ▸ hm)
          exact (o.orientation hm).mp (lt_of_le_of_ne (hlast w hw) hne)
        · obtain ⟨rfl,he⟩ := (B.ports v i).mp H
          rcases he with rfl|rfl
          · simp [down,leftDown]
          · rw [R] at hi; contradiction)
      have hz := endpoint_cost_ge _ hp
      have hsum : price (m v) ≤ ∑ v, price (m v) :=
        Finset.single_le_sum (f := fun a => price (m a)) (fun a _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    · have hR : flag (m B.right) 0 = 1 := by
        have := flag_le_one (m B.right) 0
        omega
      omega

section Weighted
variable {I : Type*} [Fintype I] (m : I → V → Fin 16) (z : I → ℝ)

def alpha (i : I) : ℝ := flag (m i B.left) 0
def beta (i : I) : ℝ := flag (m i B.right) 0
def localSlack (v : V) : ℝ := (∑ i, z i * (flag (m i v) 0 : ℝ)) - 1
def circuitSlack (i : I) : ℝ := (∑ v, (price (m i v) : ℝ)) - 4 + 2 * alpha (B := B) m i + 2 * beta (B := B) m i

theorem circuitSlack_nonnegative (o : BipolarData B)
    (leftDown : o.minorityDown B.left = true) (rightUp : o.minorityDown B.right = false)
    (hshape : ∀ i, coherent (B := B) (m i)) (hne : ∀ i, ∃ v, m i v ≠ 0) :
    ∀ i, 0 ≤ circuitSlack (B := B) m i := by
  intro i
  have H := two_terminal_charge o leftDown rightUp (m i) (hshape i) (hne i)
  push_cast at H
  have castH : (4 : ℝ) ≤ (∑ v, (price (m i v) : ℝ)) +
      2 * (flag (m i B.left) 0 : ℝ) + 2 * (flag (m i B.right) 0 : ℝ) := by exact_mod_cast H
  unfold circuitSlack alpha beta
  linarith

theorem price_mass_at (hdegrees : ∀ (v : V) (j : Fin 4), ∑ i, z i * (bit (m i v) j.val : ℝ) = 1)
    (v : V) :
    (∑ i, z i * (price (m i v) : ℝ)) + (∑ i, z i * (flag (m i v) 0 : ℝ)) = 5 := by
  have H (i : I) : (price (m i v) : ℝ) + (flag (m i v) 0 : ℝ) =
      (∑ j : Fin 4, (bit (m i v) j.val : ℝ)) + (bit (m i v) 0 : ℝ) := by
    exact_mod_cast price_add_flag (m i v)
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add,H,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  norm_num [hdegrees, show (∑ x, z x * (bit (m x v) 0 : ℝ)) = 1 from hdegrees v 0]

theorem exact_slack (hdegrees : ∀ (v : V) (j : Fin 4), ∑ i, z i * (bit (m i v) j.val : ℝ) = 1) :
    4 * ((Fintype.card V : ℝ) +
      ((∑ i, z i * alpha (B := B) m i) + (∑ i, z i * beta (B := B) m i)) / 2 -
      (∑ i, z i)) = (∑ v, localSlack m z v) + (∑ i, z i * circuitSlack (B := B) m i) := by
  have H (v : V) : (∑ i, z i * (price (m i v) : ℝ)) = 4 - localSlack m z v := by
    have := price_mass_at m z hdegrees v
    unfold localSlack
    linarith
  have Hsum : (∑ i, z i * ∑ v, (price (m i v) : ℝ)) = 4 * (Fintype.card V : ℝ) - (∑ v, localSlack m z v) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [H,Finset.sum_sub_distrib]
    simp
    ring
  unfold circuitSlack
  simp_rw [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Hsum]
  simp_rw [mul_comm _ (4 : ℝ), ← Finset.mul_sum]
  have A : (∑ i, z i * (2 * alpha (B := B) m i)) = 2 * ∑ i, z i * alpha (B := B) m i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl fun _ _ => by ring
  have D : (∑ i, z i * (2 * beta (B := B) m i)) = 2 * ∑ i, z i * beta (B := B) m i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl fun _ _ => by ring
  rw [A,D]
  ring

theorem two_terminal_upper (o : BipolarData B)
    (leftDown : o.minorityDown B.left = true) (rightUp : o.minorityDown B.right = false)
    (hshape : ∀ i, coherent (B := B) (m i)) (hne : ∀ i, ∃ v, m i v ≠ 0)
    (hnonneg : ∀ i, 0 ≤ z i)
    (hdegrees : ∀ (v : V) (j : Fin 4), ∑ i, z i * (bit (m i v) j.val : ℝ) = 1)
    (hodd : ∀ v, 1 ≤ ∑ i, z i * (flag (m i v) 0 : ℝ))
    (hleft : ∑ i, z i * alpha (B := B) m i = 1)
    (hright : ∑ i, z i * beta (B := B) m i = 1) :
    (∑ i, z i) ≤ (Fintype.card V : ℝ) + 1 := by
  have H := exact_slack (B := B) m z hdegrees
  rw [hleft,hright] at H
  have hU : 0 ≤ ∑ v, localSlack m z v :=
    Finset.sum_nonneg fun v _ => sub_nonneg.mpr (hodd v)
  have hc := circuitSlack_nonnegative m o leftDown rightUp hshape hne
  have hC : 0 ≤ ∑ i, z i * circuitSlack (B := B) m i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hnonneg i) (hc i)
  linarith

theorem upper_saturation (hdegrees : ∀ (v : V) (j : Fin 4), ∑ i, z i * (bit (m i v) j.val : ℝ) = 1)
    (hnonneg : ∀ i, 0 ≤ z i)
    (hU : ∀ v, 0 ≤ localSlack m z v)
    (hC : ∀ i, 0 ≤ circuitSlack (B := B) m i)
    (hleft : ∑ i, z i * alpha (B := B) m i = 1)
    (hright : ∑ i, z i * beta (B := B) m i = 1) :
    (∑ i, z i) = (Fintype.card V : ℝ) + 1 ↔
      (∀ v, localSlack m z v = 0) ∧ (∀ i, 0 < z i → circuitSlack (B := B) m i = 0) := by
  have H := exact_slack (B := B) m z hdegrees
  rw [hleft,hright] at H
  have hUU : 0 ≤ ∑ v, localSlack m z v := Finset.sum_nonneg fun v _ => hU v
  have hCC : 0 ≤ ∑ i, z i * circuitSlack (B := B) m i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hnonneg i) (hC i)
  constructor
  · intro h
    have u0 : ∑ v, localSlack m z v = 0 := by linarith
    have c0 : ∑ i, z i * circuitSlack (B := B) m i = 0 := by linarith
    refine ⟨?_,?_⟩
    · simpa only [Finset.mem_univ, true_implies] using
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hU v).mp u0
    · intro i hi
      have q := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hnonneg i) (hC i)).mp c0 i (Finset.mem_univ _)
      exact (mul_eq_zero.mp q).resolve_left hi.ne'
  · rintro ⟨u0,c0⟩
    have u : ∑ v, localSlack m z v = 0 := Finset.sum_eq_zero fun v _ => u0 v
    have c : ∑ i, z i * circuitSlack (B := B) m i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases (hnonneg i).eq_or_lt with he|hl
      · simp [← he]
      · simp [c0 i hl]
    linarith

end Weighted
#print axioms two_terminal_charge
#print axioms circuitSlack_nonnegative
#print axioms exact_slack
#print axioms two_terminal_upper
#print axioms upper_saturation

end TIR2.V87.AM13
