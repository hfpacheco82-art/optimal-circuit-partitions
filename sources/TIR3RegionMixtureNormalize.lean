import TIR3TreeMixtureReadout

open scoped BigOperators Classical
open TIR2.V88.Separators TIR3.TreeConvexCover TIR3.TreeMixtureReadout

namespace TIR3.RegionMixtureNormalize
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 650000

def kept (z : I → ℝ) (R : I → V → Prop) (i : I) (v : V) := 0 < z i ∧ R i v
noncomputable def w (z : I → ℝ) (R : I → V → Prop) (i : I) :=
  if ∃ v, kept z R i v then z i else 0

theorem positive (z : I → ℝ) (R : I → V → Prop) (i : I) (hp : 0 < w z R i) :
    0 < z i ∧ ∃ c, kept z R i c := by
  unfold w at hp
  split at hp
  next h => exact ⟨hp,h⟩
  next h => exact (lt_irrefl 0 hp).elim

theorem kept_eq (z : I → ℝ) (R : I → V → Prop) (i : I) (h : 0 < z i) :
    kept z R i = R i := by
  funext v
  apply propext
  simp [kept,h]

theorem mass_point (z : I → ℝ) (R : I → V → Prop) (i : I) (h : 0 ≤ z i)
    (a b : V) :
    (if kept z R i a then w z R i else 0) = (if R i a then z i else 0) ∧
    (if kept z R i a ∧ ¬ kept z R i b then w z R i else 0) =
      (if R i a ∧ ¬ R i b then z i else 0) := by
  rcases h.eq_or_lt with h|h
  · have Z : w z R i = 0 := by simp [w,← h]
    simp [Z,← h]
  · have e := kept_eq z R i h
    rw [e]
    have H : R i a → w z R i = z i := fun ha => if_pos ⟨a,e.symm ▸ ha⟩
    by_cases A : R i a <;> by_cases B : R i b <;> simp [A,B,H]

theorem tree_law (G : SimpleGraph V) (T : G.IsTree) (z : I → ℝ) (R : I → V → Prop)
    (hz : ∀ i, 0 ≤ z i) (hR : ∀ i, 0 < z i → Conn G.Adj (R i))
    (cover : ∀ v, (∑ i, if R i v then z i else 0) = 1) :
    ∃ p : Finset I → ℝ,
      Mix (kept z R) (w z R) 1 p ∧
      (∀ P, 0 < p P → ∀ i ∈ P, 0 < z i ∧ (∃ c, kept z R i c) ∧ Conn G.Adj (kept z R i)) ∧
      ∀ a b, (∑ P : Finset I, if cut (kept z R) P a b then p P else 0) =
          ∑ i, if R i a ∧ ¬ R i b then z i else 0 := by
  have K (i : I) : Conn G.Adj (kept z R i) := by
    by_cases h : 0 < z i
    · rw [kept_eq z R i h]; exact hR i h
    · exact fun a _ ha _ => (h ha.1).elim
  have W (i : I) : 0 ≤ w z R i := by unfold w; split <;> simp [hz]
  obtain ⟨p,hp⟩ := probability G (kept z R) T K (w z R) W (fun i h => (positive z R i h).2)
    (fun c => (Finset.sum_congr rfl (fun i _ => (mass_point z R i (hz i) c c).1)).trans (cover c))
  refine ⟨p,hp,?_,?_⟩
  · intro P hP i hi
    have H := positive z R i (positive_member (kept z R) hp hP hi)
    exact ⟨H.1,H.2,K i⟩
  · intro a b
    rw [cut_mass (kept z R) hp]
    exact Finset.sum_congr rfl (fun i _ => (mass_point z R i (hz i) a b).2)

end TIR3.RegionMixtureNormalize
#print axioms TIR3.RegionMixtureNormalize.tree_law
