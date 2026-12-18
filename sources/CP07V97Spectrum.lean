import CP05Walsh
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CP07V97
open scoped BigOperators
noncomputable section

/-- Two lists of closed pieces, with the passage parity coordinates eliminated
using the even-parity rule for a connected component containing both passages. -/
def OpenEffects (c : ℕ) : Set ℤ :=
  {d | ∃ l r : ℕ, l ≤ c ∧ r ≤ c ∧ d = (l : ℤ) - r}

/-- Both passage coordinates are free to achieve an even total parity. -/
theorem open_port_parity (l r : ℕ) :
    ∃ p q : ℕ, p ≤ 1 ∧ q ≤ 1 ∧ Even (l+r+p+q) := by
  refine ⟨(l+r)%2,0,by omega,by omega,?_⟩
  refine ⟨(l+r)/2 + (l+r)%2, ?_⟩
  omega

theorem open_effects_iff (c : ℕ) (d : ℤ) :
    d ∈ OpenEffects c ↔ -(c : ℤ) ≤ d ∧ d ≤ c := by
  change (∃ l r : ℕ, l ≤ c ∧ r ≤ c ∧ d = (l : ℤ) - r) ↔ _
  constructor
  · rintro ⟨l,r,hl,hr,rfl⟩
    omega
  · rintro ⟨hl,hr⟩
    by_cases h : 0 ≤ d
    · exact ⟨d.toNat,0,by omega,by omega,by omega⟩
    · exact ⟨0,(-d).toNat,by omega,by omega,by omega⟩

/-- A closed overlap component has no passage parity available. -/
def ClosedEffects (c : ℕ) : Set ℤ :=
  {d | ∃ l r : ℕ, l ≤ c ∧ r ≤ c ∧ Even (l+r) ∧ d = (l : ℤ) - r}

theorem closed_effects_iff (c : ℕ) (d : ℤ) :
    d ∈ ClosedEffects c ↔ Even d ∧ -(2 * (c/2 : ℕ) : ℤ) ≤ d ∧
      d ≤ (2 * (c/2 : ℕ) : ℤ) := by
  change (∃ l r : ℕ, l ≤ c ∧ r ≤ c ∧ Even (l+r) ∧ d = (l : ℤ) - r) ↔ _
  simp only [even_iff_two_dvd]
  constructor
  · rintro ⟨l,r,hl,hr,⟨t,ht⟩,rfl⟩
    refine ⟨⟨(t:ℤ)-r,by omega⟩,?_,?_⟩ <;> omega
  · rintro ⟨⟨t,rfl⟩,hl,hr⟩
    by_cases h : 0 ≤ t
    · refine ⟨(2*t).toNat,0,by omega,by omega,⟨t.toNat,by omega⟩,by omega⟩
    · refine ⟨0,(-2*t).toNat,by omega,by omega,⟨(-t).toNat,by omega⟩,by omega⟩

theorem v97_spectrum (m : ℕ) (d : ℤ) :
    d ∈ OpenEffects (2*m) ↔ -(2 * (m : ℤ)) ≤ d ∧ d ≤ 2 * (m : ℤ) := by
  simpa using open_effects_iff (2*m) d

theorem v98_closed_region_spectrum (d : ℕ) (e : ℤ) :
    e ∈ ClosedEffects (2*d+1) ↔ Even e ∧ -(2 * (d : ℤ)) ≤ e ∧ e ≤ 2 * (d : ℤ) := by
  rw [closed_effects_iff]
  have h : (2*d+1)/2=d := by omega
  rw [h]

theorem leaf_interior_ge_four (s e : ℕ)
    (npos : 0 < s) (hdegree : 3*s = 2*e+2) (hsimple : s = 2 → e ≤ 1) :
    4 ≤ s := by
  by_contra! h
  have E : s = 2 := by omega
  have F := hsimple E
  omega

theorem restricted_vertex_lower {I : Type*} [Fintype I] (m N : ℕ) (s e : I → ℕ)
    (hN : 2*m + ∑ i, s i ≤ N)
    (npos : ∀ i, 0 < s i)
    (hdegree : ∀ i, 3*s i=2*e i+2)
    (hsimple : ∀ i, s i=2 → e i ≤ 1) :
    2*m+4*Fintype.card I ≤ N := by
  have h : (∑ i : I, 4) ≤ ∑ i, s i := Finset.sum_le_sum (fun i _ =>
    leaf_interior_ge_four _ _ (npos i) (hdegree i) (hsimple i))
  simp at h
  omega

theorem capacity_sufficient (r : ℕ) : (r+1)/2 ≤ 2*((r+3)/4) := by omega

/-- The arithmetic of balanced signed sums. The two ordinary counts are bounded
by the sizes of the selected positive/negative groups, not by the full rank. -/
theorem balanced_entry (r s p q : ℕ) (hs : s ≤ r) (hp : p ≤ (s+1)/2)
    (hq : q ≤ s/2) : |(p : ℤ) - q| ≤ ((r+1)/2 : ℕ) := by
  rw [abs_le]
  omega

end
end CP07V97
