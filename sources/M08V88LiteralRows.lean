import M08V88Closing
import M08V85Circuit

open scoped BigOperators
namespace TIR2.M08.V88

variable {P E : Type*} [DecidableEq P]
variable (sig : P → E → ZMod 2)

/-- A row that meets a candidate in exactly two occurrences forces the two choices
to agree in every zero-syndrome subcolumn. Only included (not deleted) rows matter. -/
theorem included_row_pair {S A : Finset P} (hAS : A ⊆ S)
    (hz : ∀ e, ∑ p ∈ A, sig p e = 0)
    {x y : P} (e : E)
    (he : ∀ p ∈ S, sig p e = (if p=x then 1 else 0)+(if p=y then 1 else 0)) :
    x ∈ A ↔ y ∈ A := by
  have H := hz e
  rw [Finset.sum_congr rfl (fun p hp => he p (hAS hp)),Finset.sum_add_distrib] at H
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [Finset.sum_ite_eq',hx,hy] at *

/-- The active-row graph can be used after removing port rows, provided its remaining
two-point rows still connect the candidate. This proves literal minimality, not rank
sufficiency for an abstract replacement catalogue. -/
theorem literal_of_pair_connected
    (S : Finset P) (hs : S.Nonempty)
    (hz : ∀ e, ∑ p ∈ S, sig p e = 0)
    (adj : P → P → Prop)
    (hrow : ∀ {p q}, adj p q → p ≠ q ∧ ∃ e, ∀ x ∈ S,
      sig x e = (if x=p then 1 else 0)+(if x=q then 1 else 0))
    (hconn : ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen adj p q) :
    M08.V85.Circuit sig S := by
  refine ⟨hs,hz,?_⟩
  intro A hAS hA ha
  obtain ⟨p,hp⟩ := hA
  apply Finset.Subset.antisymm hAS
  intro q hq
  have path := hconn p (hAS hp) q hq
  clear hq
  induction path with
  | refl => exact hp
  | tail h he IH =>
    obtain ⟨_,e,he⟩ := hrow he
    exact (included_row_pair sig hAS ha e he).mp IH

variable [Fintype P]
abbrev LCols := {S : Finset P // M08.V85.Circuit sig S}
noncomputable instance : Fintype (LCols sig) := Fintype.ofFinite _

def LiteralFeasible (z : LCols sig → ℝ) : Prop :=
  (∀ c, 0 ≤ z c) ∧
  (∀ p : P, ∑ c, z c * (if p ∈ c.1 then 1 else 0) = 1) ∧
  (∀ H : Finset P, Odd H.card →
    1 ≤ ∑ c, z c * (if Odd (H ∩ c.1).card then 1 else 0))

/-- If every part of a partition is an actual literal circuit, the indicator solution
is feasible in the full LP, on *all* literal columns and *all* odd rows. -/
theorem witness_partition {C : Type*} [DecidableEq C] [Fintype C]
    (owner : P → C) (col : C ↪ LCols sig)
    (hc : ∀ c p, p ∈ (col c).1 ↔ owner p = c) :
    ∃ z, LiteralFeasible sig z ∧ (∑ c, z c) = (Fintype.card C : ℝ) ∧
      ∀ c, z c = (if c ∈ Finset.univ.map col then 1 else 0) := by
  classical
  let sel := Finset.univ.map col
  let z : LCols sig → ℝ := fun c => if c ∈ sel then 1 else 0
  have sum_indicator (f : LCols sig → ℝ) : (∑ c, z c * f c) = ∑ c : C, f (col c) := by
    change (∑ c, (if c ∈ sel then 1 else 0) * f c) = _
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun c => c ∈ sel) = sel by simp]
    exact Finset.sum_map _ _ _
  refine ⟨z,⟨fun c => by dsimp [z]; split <;> norm_num,?_,?_⟩,?_,fun c => rfl⟩
  · intro p
    rw [sum_indicator]
    simp [hc,Finset.sum_ite_eq']
  · intro H hH
    rw [sum_indicator]
    have hn : H.card = ∑ c : C, (H ∩ (col c).1).card := by
      convert Finset.card_eq_sum_card_fiberwise (s:=H) (t:=(Finset.univ : Finset C))
        (f:=owner) (fun _ _ => Finset.mem_univ _) using 1
      apply Finset.sum_congr rfl fun c _ => congrArg Finset.card ?_
      ext p
      simp [hc]
    have ht := (Finset.odd_sum_iff_odd_card_odd
      (s := (Finset.univ : Finset C)) (fun c => (H ∩ (col c).1).card)).mp (hn ▸ hH)
    rw [← Finset.sum_filter]
    norm_num
    apply Finset.card_pos.mp
    rw [Nat.odd_iff] at ht
    omega
  · simpa using sum_indicator (fun _ => 1)

end TIR2.M08.V88
