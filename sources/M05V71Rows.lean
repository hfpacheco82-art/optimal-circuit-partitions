import M05V71Parity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

noncomputable section
open scoped BigOperators
namespace M05.V71

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]

def flip {E : Type*} (p : Half E) : Half E := (p.1,!p.2)

variable (vert : Half E → V)

def insideBit (S : Finset V) (b : Half E → Bit) (v : V) : Bit :=
  ∑ p ∈ ports vert v, if vert (flip p) ∈ S then b p else 0

def insideEdge (S : Finset V) (e : E) : Prop :=
  vert (e,false) ∈ S ∧ vert (e,true) ∈ S

instance (S : Finset V) (e : E) : Decidable (insideEdge vert S e) := by
  unfold insideEdge
  infer_instance

def supportRead (S : Finset V) (omitAt : V → Option (Half E))
    (h : V → Bit) (a : Half E → Bit) : Bit :=
  ∑ v ∈ S, match omitAt v with
    | none => h v
    | some p => a p

def compressedRead (S : Finset V) (L : V → Bit) (A : E → Bit) : Bit :=
  (∑ v ∈ S, L v) + ∑ e, if insideEdge vert S e then A e else 0

theorem internal_half_pair (S : Finset V) (b : Half E → Bit) :
    (∑ v ∈ S, insideBit vert S b v) =
      ∑ e, if insideEdge vert S e then obsE b e else 0 := by
  classical
  unfold insideBit ports
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  have g (t : Bool) :
      (∑ v ∈ S, if vert (e,t) = v then (if vert (flip (e,t)) ∈ S then b (e,t) else 0)
          else 0) = if vert (e,t) ∈ S then
            (if vert (flip (e,t)) ∈ S then b (e,t) else 0) else 0 := by
    simp [Finset.sum_ite_eq']
  simp only [Fintype.sum_bool, g, flip, Bool.not_false, Bool.not_true, insideEdge,obsE]
  by_cases hx : vert (e,false) ∈ S <;> by_cases hy : vert (e,true) ∈ S <;>
    simp [hx,hy,add_comm]

theorem support_read_exact (cubic : ∀ v, (ports vert v).card = 3)
    (S : Finset V) (omitAt : V → Option (Half E))
    (valid : ∀ v ∈ S,
      match omitAt v with
      | none => ∀ p ∈ ports vert v, vert (flip p) ∈ S
      | some q => q ∈ ports vert v ∧
        ∀ p ∈ ports vert v, vert (flip p) ∈ S ↔ p ≠ q)
    (h : V → Bit) (a : Half E → Bit) :
    supportRead S omitAt h a =
      compressedRead vert S (obsL vert a) (obsE (halfBits vert h a)) := by
  classical
  unfold supportRead compressedRead
  rw [← internal_half_pair, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hh := valid v hv
  let b := halfBits vert h a
  have hs : h v = obsL vert a v + sumPorts vert b v := by
    exact (congrFun (star_roundtrip vert cubic h a) v).symm
  cases ho : omitAt v with
  | none =>
    rw [ho] at hh
    change h v = obsL vert a v + insideBit vert S b v
    rw [hs]
    congr 1
    unfold sumPorts insideBit
    apply Finset.sum_congr rfl
    intro p hp
    rw [if_pos (hh p hp)]
  | some p =>
    rw [ho] at hh
    have hvp : vert p = v := (Finset.mem_filter.mp hh.1).2
    have hp : a p = h v + b p := by
      unfold b halfBits
      rw [hvp,bit_add_cancel]
    change a p = obsL vert a v + insideBit vert S b v
    rw [hp,hs,add_assoc]
    congr 1
    have hre : insideBit vert S b v =
        ∑ q ∈ (ports vert v).erase p, b q := by
      unfold insideBit
      rw [← Finset.sum_filter]
      congr 1
      ext q
      simp only [Finset.mem_filter,Finset.mem_erase]
      constructor
      · intro t; exact ⟨(hh.2 q t.1).1 t.2,t.1⟩
      · intro t; exact ⟨t.2,(hh.2 q t.2).2 t.1⟩
    rw [hre]
    have hsplit := Finset.sum_erase_add (f := b) _ hh.1
    unfold sumPorts
    rw [← hsplit, add_assoc, bit_add_self, add_zero]

def R (x : Bit) : ℝ := x.val

theorem R_nonneg (x : Bit) : 0 ≤ R x := Nat.cast_nonneg _

theorem R_cases (x : Bit) : R x = 0 ∨ R x = 1 := by
  have h := ZMod.val_lt x
  unfold R
  rcases (show x.val = 0 ∨ x.val = 1 by omega) with hz|ho
  · simp [hz]
  · simp [ho]

theorem R_zero : R 0 = 0 := by simp [R]
theorem R_one : R 1 = 1 := by
  change ((1 : Bit).val : ℝ) = 1
  rw [ZMod.val_one_eq_one_mod]
  norm_num

/-- Literal odd-row reading of a weighted catalogue with optional half-columns. -/
def literalRow (S : I → Finset V) (omitAt : I → V → Option (Half E))
    (l : V → ℝ) (p : E → ℝ) (a₀ : Half E → ℝ) (x : I → ℝ)
    (h : V → Bit) (c : Half E → Bit) : ℝ :=
  (∑ v, l v * R (obsL vert c v)) +
  (∑ e, p e * R (obsE (halfBits vert h c) e)) +
  (∑ q, a₀ q * R (halfBits vert h c q)) +
  ∑ j, x j * R (supportRead (S j) (omitAt j) h c)

def reducedRow (S : I → Finset V) (l : V → ℝ) (d : E → ℝ) (x : I → ℝ)
    (L : V → Bit) (A : E → Bit) : ℝ :=
  (∑ v, l v * R (L v)) + (∑ e, d e * R (A e)) +
  ∑ j, x j * R (compressedRead vert (S j) L A)

def ValidSupports (S : I → Finset V) (omitAt : I → V → Option (Half E)) :=
  ∀ j v, v ∈ S j →
    match omitAt j v with
    | none => ∀ p ∈ ports vert v, vert (flip p) ∈ S j
    | some q => q ∈ ports vert v ∧
      ∀ p ∈ ports vert v, vert (flip p) ∈ S j ↔ p ≠ q

theorem literal_eq_reduced (cubic : ∀ v, (ports vert v).card = 3)
    (S : I → Finset V) (omitAt : I → V → Option (Half E))
    (valid : ValidSupports vert S omitAt) (l : V → ℝ) (d : E → ℝ) (x : I → ℝ)
    (h : V → Bit) (c : Half E → Bit) :
    literalRow vert S omitAt l d (fun _ => 0) x h c =
      reducedRow vert S l d x (obsL vert c) (obsE (halfBits vert h c)) := by
  simp [literalRow,reducedRow,support_read_exact vert cubic _ _ (valid _) h c]

/-- Every reduced row is obtained from a literal row and every literal row
    maps to a reduced row. Here all columns are L,D and support columns. -/
theorem odd_row_equivalence (cubic : ∀ v, (ports vert v).card = 3)
    (S : I → Finset V) (omitAt : I → V → Option (Half E))
    (valid : ValidSupports vert S omitAt) (l : V → ℝ) (d : E → ℝ) (x : I → ℝ) :
    (∀ h c, rawTotal h c = 1 →
      1 ≤ literalRow vert S omitAt l d (fun _ => 0) x h c) ↔
    (∀ L A, (∑ e, A e) = 1 → 1 ≤ reducedRow vert S l d x L A) := by
  constructor
  · intro hp L A ho
    obtain ⟨h,c,hL,hA,_⟩ := odd_row_realized vert cubic L A
    have hh := hp h c (by rw [raw_parity_compressed vert cubic,hA,ho])
    rwa [literal_eq_reduced vert cubic S omitAt valid,hL,hA] at hh
  · intro hp h c hh
    rw [literal_eq_reduced vert cubic S omitAt valid]
    exact hp _ _ (by rwa [← raw_parity_compressed vert cubic])

theorem R_zeroEnd_false (A : E → Bit) (e : E) : R (zeroEnd A (e,false)) = 0 := R_zero
theorem R_zeroEnd_true (A : E → Bit) (e : E) : R (zeroEnd A (e,true)) = R (A e) := by
  simp [zeroEnd,edgeChoose]

/-- Use a minimum-parity representative chosen edgewise. The two half
    columns recombine exactly into one full D column in *every* reduced odd row. -/
theorem project_odd_rows (cubic : ∀ v, (ports vert v).card = 3)
    (S : I → Finset V) (omitAt : I → V → Option (Half E))
    (valid : ValidSupports vert S omitAt) (l : V → ℝ) (p m : E → ℝ) (x : I → ℝ)
    (verified : ∀ h c, rawTotal h c = 1 →
      1 ≤ literalRow vert S omitAt l p (fun q => m q.1) x h c) :
    ∀ L A, (∑ e, A e) = 1 →
      1 ≤ reducedRow vert S l (fun e => p e + m e) x L A := by
  intro L A hA
  let h := recoverStar vert L (zeroEnd A)
  let c := recoverCorner vert L (zeroEnd A)
  have he : halfBits vert h c = zeroEnd A := halfBits_roundtrip vert L _
  have hl : obsL vert c = L := obsL_roundtrip vert cubic _ _
  have ha : obsE (zeroEnd A) = A := obsE_choose A _
  have ht := verified h c (by rw [raw_parity_compressed vert cubic,he,ha,hA])
  unfold literalRow at ht
  simp_rw [support_read_exact vert cubic _ _ (valid _)] at ht
  rw [hl,he,ha,Fintype.sum_prod_type] at ht
  simp only [Fintype.sum_bool, R_zeroEnd_false, R_zeroEnd_true, mul_zero,zero_add,add_zero] at ht
  unfold reducedRow
  simp only [add_mul,Finset.sum_add_distrib]
  linarith

end M05.V71
