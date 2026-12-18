import M07V80OrderFinal

namespace TIR2.V87

/-- Bits 0,1,2 encode the omitted-incidence corners; bit 3 encodes the star. -/
def bit (m : Fin 16) (i : Nat) : Nat := m.val / (2 ^ i) % 2

def flag (m : Fin 16) (i : Fin 3) : Nat :=
  ((Finset.univ.filter (fun j : Fin 4 => j.val ≠ i.val)).sum
    (fun j => bit m j.val)) % 2

def price (m : Fin 16) : Nat :=
  (∑ j : Fin 4, bit m j.val) + bit m 0 - flag m 0

def zeroMasks : Finset (Fin 16) := {0, 2, 4, 8}
def endpointMasks : Finset (Fin 16) := {1, 6, 9, 10, 12, 14}
def allowedMasks : Finset (Fin 16) := insert 7 (zeroMasks ∪ endpointMasks)

theorem table_zero : ∀ m : Fin 16, price m = 0 ↔ m ∈ zeroMasks := by decide
def endpoint (m : Fin 16) : Prop :=
  (flag m 0 = 0 ∧ (flag m 1 = 1 ∨ flag m 2 = 1)) ∨
  (flag m 0 = 1 ∧ flag m 1 = 0 ∧ flag m 2 = 0)

def unflagged (m : Fin 16) : Prop := flag m 0 = 0 ∧ flag m 1 = 0 ∧ flag m 2 = 0

instance (m : Fin 16) : Decidable (endpoint m) := by unfold endpoint; infer_instance
instance (m : Fin 16) : Decidable (unflagged m) := by unfold unflagged; infer_instance

theorem table_all_prices :
    (List.ofFn price : List Nat) = [0,2,0,2,0,2,2,4,0,2,2,4,2,4,2,4] := by decide
theorem table_endpoint : ∀ m : Fin 16, price m = 2 ∧ endpoint m ↔ m ∈ endpointMasks := by decide
theorem table_trio : ∀ m : Fin 16, price m = 4 ∧ unflagged m ↔ m = 7 := by decide
theorem nonendpoint_price_two :
    ∀ m : Fin 16, price m = 2 ∧ ¬ endpoint m ↔ m = 3 ∨ m = 5 := by decide

/-- Explicit even-flag correction, before taking weighted sums. -/
def loss (m : Fin 16) (i : Fin 3) : Nat :=
  ((Finset.univ.filter (fun j : Fin 4 => j.val ≠ i.val)).sum
    (fun j => bit m j.val)) / 2

theorem flag_count : ∀ (m : Fin 16) (i : Fin 3),
    flag m i + 2 * loss m i =
      (Finset.univ.filter (fun j : Fin 4 => j.val ≠ i.val)).sum
        (fun j => bit m j.val) := by decide

theorem flag_le_occurrence_count : ∀ (m : Fin 16) (i : Fin 3),
    flag m i ≤ (Finset.univ.filter (fun j : Fin 4 => j.val ≠ i.val)).sum
        (fun j => bit m j.val) := by decide

/-- Physical local masses of the literal tight slices. -/
structure Slice where
  l : ℝ
  x₀ : ℝ
  x₁ : ℝ
  x₂ : ℝ
  d₀ : ℝ
  d₁ : ℝ
  d₂ : ℝ
  b : ℝ
  f : ℝ
  z : ℝ
  nonneg_l : 0 ≤ l
  nonneg_x₀ : 0 ≤ x₀
  nonneg_x₁ : 0 ≤ x₁
  nonneg_x₂ : 0 ≤ x₂
  nonneg_d₀ : 0 ≤ d₀
  nonneg_d₁ : 0 ≤ d₁
  nonneg_d₂ : 0 ≤ d₂
  nonneg_b : 0 ≤ b
  nonneg_f : 0 ≤ f
  nonneg_z : 0 ≤ z
  c₀ : l + x₀ + d₀ = 1
  c₁ : l + x₁ + d₁ + b + f = 1
  c₂ : l + x₂ + d₂ + b + f = 1
  star : z + d₀ + d₁ + d₂ + f = 1
  minor : d₁ + d₂ + b + f = 1 - l

namespace Slice

def h₁ (s : Slice) : ℝ := 1 - s.l - (s.d₀ + s.d₂ + s.f)
def h₂ (s : Slice) : ℝ := 1 - s.l - (s.d₀ + s.d₁ + s.f)

theorem bounds (s : Slice) (h1 : 0 ≤ s.h₁) (h2 : 0 ≤ s.h₂) :
    s.h₁ ∈ Set.Icc (0 : ℝ) 1 ∧ s.h₂ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
  · unfold h₁
    linarith [s.nonneg_l, s.nonneg_d₀, s.nonneg_d₂, s.nonneg_f]
  · unfold h₂
    linarith [s.nonneg_l, s.nonneg_d₀, s.nonneg_d₁, s.nonneg_f]

theorem propagation_major₁ (s : Slice) (h1 : 0 ≤ s.h₁)
    (hA : s.d₁ + s.b + s.x₀ = 0) : s.l = 1 := by
  have hd : s.d₁ = 0 := by linarith [s.nonneg_d₁, s.nonneg_b, s.nonneg_x₀]
  have hb : s.b = 0 := by linarith [s.nonneg_d₁, s.nonneg_b, s.nonneg_x₀]
  have hx : s.x₀ = 0 := by linarith [s.nonneg_d₁, s.nonneg_b, s.nonneg_x₀]
  unfold h₁ at h1
  linarith [s.c₀, s.minor, s.nonneg_d₂, s.nonneg_f]

theorem propagation_major₂ (s : Slice) (h2 : 0 ≤ s.h₂)
    (hA : s.d₂ + s.b + s.x₀ = 0) : s.l = 1 := by
  have hd : s.d₂ = 0 := by linarith [s.nonneg_d₂, s.nonneg_b, s.nonneg_x₀]
  have hb : s.b = 0 := by linarith [s.nonneg_d₂, s.nonneg_b, s.nonneg_x₀]
  have hx : s.x₀ = 0 := by linarith [s.nonneg_d₂, s.nonneg_b, s.nonneg_x₀]
  unfold h₂ at h2
  linarith [s.c₀, s.minor, s.nonneg_d₁, s.nonneg_f]

theorem propagation_minor (s : Slice) (h1 : s.h₁ = 0) (h2 : s.h₂ = 0)
    (hA : s.d₀ + s.f = 0) : s.l = 1 := by
  have hd : s.d₀ = 0 := by linarith [s.nonneg_d₀, s.nonneg_f]
  have hf : s.f = 0 := by linarith [s.nonneg_d₀, s.nonneg_f]
  unfold h₁ at h1
  unfold h₂ at h2
  have hl : s.l ≤ 1 := by linarith [s.c₀, s.nonneg_x₀, s.nonneg_d₀]
  linarith [s.minor, s.nonneg_b]

theorem masses_forced (s : Slice) (hl : s.l = 1) :
    s.x₀ = 0 ∧ s.x₁ = 0 ∧ s.x₂ = 0 ∧ s.d₀ = 0 ∧ s.d₁ = 0 ∧
    s.d₂ = 0 ∧ s.b = 0 ∧ s.f = 0 ∧ s.z = 1 := by
  have hx₀ : s.x₀ = 0 := by linarith [s.c₀, s.nonneg_x₀, s.nonneg_d₀]
  have hd₀ : s.d₀ = 0 := by linarith [s.c₀, s.nonneg_x₀, s.nonneg_d₀]
  have hx₁ : s.x₁ = 0 := by linarith [s.c₁, s.nonneg_x₁, s.nonneg_d₁, s.nonneg_b, s.nonneg_f]
  have hd₁ : s.d₁ = 0 := by linarith [s.c₁, s.nonneg_x₁, s.nonneg_d₁, s.nonneg_b, s.nonneg_f]
  have hb : s.b = 0 := by linarith [s.c₁, s.nonneg_x₁, s.nonneg_d₁, s.nonneg_b, s.nonneg_f]
  have hf : s.f = 0 := by linarith [s.c₁, s.nonneg_x₁, s.nonneg_d₁, s.nonneg_b, s.nonneg_f]
  have hx₂ : s.x₂ = 0 := by linarith [s.c₂, s.nonneg_x₂, s.nonneg_d₂]
  have hd₂ : s.d₂ = 0 := by linarith [s.c₂, s.nonneg_x₂, s.nonneg_d₂]
  exact ⟨hx₀,hx₁,hx₂,hd₀,hd₁,hd₂,hb,hf,by linarith [s.star]⟩

end Slice
end TIR2.V87
