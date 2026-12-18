import M06V75Parity

open scoped BigOperators
namespace M06.V75
variable {X : Type*}

theorem circular_fibre {m : ℕ} (x y : Fin (m+1) → ℝ) (whole empty k halfN : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hx : ∀ i, 0 ≤ x i)
    (hstart : ∀ i, x i + y i = 1)
    (hend : ∀ i : Fin m, x i.succ + y i.castSucc = 1)
    (hcover : whole + 2 * x 0 + 3 * y 0 = k)
    (htotal : empty + whole + ∑ i, (x i + y i) = k + halfN) :
    ∃! θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (∀ i, y i = θ ∧ x i = 1 - θ) ∧
      whole = k - 2 - θ ∧ empty = halfN - (m+1 : ℕ) + 2 + θ := by
  let θ := y 0
  have yc : ∀ i, y i = θ := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h := hstart i.succ
      have hh := hend i
      simpa only [ih] using (show y i.succ = y i.castSucc by linarith)
  have xc : ∀ i, x i = 1 - θ := fun i => by have h := hstart i; rw [yc i] at h; linarith
  have hor : 0 ≤ θ := hy 0
  have hle : θ ≤ 1 := by have h := hx 0; rw [xc] at h; linarith
  have hw : whole = k - 2 - θ := by rw [xc, yc] at hcover; linarith
  simp only [hstart, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htotal
  exact ⟨θ, ⟨hor, hle, fun i => ⟨yc i,xc i⟩,hw,by linarith⟩,
    fun z hz => (hz.2.2.1 0).1.symm⟩

def massAt (support : Finset X) (u : X → ℝ) {I : Type*} [DecidableEq I]
    (tag : X → I) (i : I) := ∑ x ∈ support.filter (fun x => tag x = i), u x

theorem positive_mass_has_support (support : Finset X) (u : X → ℝ) {I : Type*} [DecidableEq I]
    (tag : X → I) (i : I) (h : 0 < massAt support u tag i) :
    ∃ x ∈ support, 0 < u x ∧ tag x = i := by
  classical
  by_contra! hbad
  have hnon : massAt support u tag i ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hx
    by_contra! hp
    exact hbad x hs hp hi
  linarith

inductive CycleTag (m : ℕ) where
  | empty | whole | pair : Fin m → CycleTag m | triple : Fin m → CycleTag m
  deriving DecidableEq

theorem complete_one_catalogue {m : ℕ} (support : Finset X) (u : X → ℝ)
    (tag : X → CycleTag m) (θ : ℝ)
    (hpair : ∀ i, massAt support u tag (.pair i) = 1 - θ)
    (htriple : ∀ i, massAt support u tag (.triple i) = θ) :
    (θ < 1 → ∀ i, ∃ x ∈ support, 0 < u x ∧ tag x = .pair i) ∧
    (0 < θ → ∀ i, ∃ x ∈ support, 0 < u x ∧ tag x = .triple i) ∧
    ((∀ i, ∃ x ∈ support, 0 < u x ∧ tag x = .pair i) ∨
     (∀ i, ∃ x ∈ support, 0 < u x ∧ tag x = .triple i)) := by
  have hp (h : θ < 1) i := positive_mass_has_support support u tag (.pair i) (by rw [hpair]; linarith)
  have ht (h : 0 < θ) i := positive_mass_has_support support u tag (.triple i) (by rw [htriple]; exact h)
  exact ⟨hp, ht, if h : θ < 1 then Or.inl (hp h) else Or.inr (ht (by linarith))⟩

#print axioms positive_mass_has_support
#print axioms circular_fibre
#print axioms complete_one_catalogue
end M06.V75
