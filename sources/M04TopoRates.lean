import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace TIR2.Amigo04.Topology

/-- On a connected component, ordinary Euler rank is affine in the cubic degree counts. -/
theorem rank_from_handshake (v₁ v₂ v₃ e : ℕ)
    (handshake : 2*e = v₁+2*v₂+3*v₃) :
    (e:ℚ) - ((v₁:ℚ)+v₂+v₃) + 1 = 1+((v₃:ℚ)-v₁)/2 := by
  have hh : 2*(e:ℚ) = (v₁:ℚ)+2*(v₂:ℚ)+3*(v₃:ℚ) := by exact_mod_cast handshake
  linarith

theorem tetra_degree_budget (v₁ v₂ v₃ : ℕ)
    (n₂ : 2 ≤ v₁+v₂+v₃) (h₂ : v₁+v₂+v₃=2 → v₂=0 ∧ v₃=0)
    (h₃ : v₁+v₂+v₃=3 → v₃=0) :
    1 ≤ (v₁:ℚ)/2+v₂/3+v₃/4 := by
  by_cases hn : 4 ≤ v₁+v₂+v₃
  · have hh : 4 ≤ (v₁:ℚ)+v₂+v₃ := by exact_mod_cast hn
    have H1 : 0 ≤ (v₁:ℚ) := by positivity
    have H2 : 0 ≤ (v₂:ℚ) := by positivity
    have H3 : 0 ≤ (v₃:ℚ) := by positivity
    linarith
  · have hs : v₁+v₂+v₃=2 ∨ v₁+v₂+v₃=3 := by omega
    rcases hs with hs | hs
    · obtain ⟨rfl,rfl⟩ := h₂ hs
      have hv : v₁=2 := by omega
      simp [hv]
    · have h := h₃ hs
      have hh : (v₁:ℚ)+v₂+v₃=3 := by exact_mod_cast hs
      simp [h] at hh ⊢
      linarith [show 0 ≤ (v₁:ℚ) by positivity]

theorem cubic_degree_budget (v₁ v₂ v₃ e : ℕ)
    (handshake : 2*e=v₁+2*v₂+3*v₃)
    (n₂ : 2 ≤ v₁+v₂+v₃) (h₂ : v₁+v₂+v₃=2 → v₂=0 ∧ v₃=0)
    (h₃ : v₁+v₂+v₃=3 → v₃=0) (h₄ : v₁+v₂+v₃=4 → v₃≤2) :
    1 ≤ (v₁:ℚ)/2+v₂/3+v₃/6 := by
  have H1 : 0 ≤ (v₁:ℚ) := by positivity
  have H2 : 0 ≤ (v₂:ℚ) := by positivity
  have H3 : 0 ≤ (v₃:ℚ) := by positivity
  by_cases hn : 6 ≤ v₁+v₂+v₃
  · have hh : 6 ≤ (v₁:ℚ)+v₂+v₃ := by exact_mod_cast hn
    linarith
  · have hs : v₁+v₂+v₃=2 ∨ v₁+v₂+v₃=3 ∨ v₁+v₂+v₃=4 ∨ v₁+v₂+v₃=5 :=
      by omega
    rcases hs with hs | hs | hs | hs
    · obtain ⟨rfl,rfl⟩ := h₂ hs
      have hv : v₁=2 := by omega
      simp [hv]
    · have h := h₃ hs
      have hh : (v₁:ℚ)+v₂+v₃=3 := by exact_mod_cast hs
      simp [h] at hh ⊢
      linarith
    · have hh : (v₁:ℚ)+v₂+v₃=4 := by exact_mod_cast hs
      have hv : (v₃:ℚ)≤2 := by exact_mod_cast h₄ hs
      linarith
    · have hh : (v₁:ℚ)+v₂+v₃=5 := by exact_mod_cast hs
      have hv : (v₃:ℚ)≤4 := by exact_mod_cast (show v₃≤4 by omega)
      linarith

theorem v62_rank_tetra (v₁ v₂ v₃ e : ℕ)
    (handshake : 2*e = v₁+2*v₂+3*v₃) (n₂ : 2 ≤ v₁+v₂+v₃)
    (h₂ : v₁+v₂+v₃=2 → v₂=0 ∧ v₃=0) (h₃ : v₁+v₂+v₃=3 → v₃=0) :
    (e:ℚ) - ((v₁:ℚ)+v₂+v₃) + 1 ≤ (v₂:ℚ)/3+3*v₃/4 := by
  rw [rank_from_handshake _ _ _ _ handshake]
  linarith [tetra_degree_budget _ _ _ n₂ h₂ h₃]

theorem v62_rank_cubic (v₁ v₂ v₃ e : ℕ)
    (handshake : 2*e = v₁+2*v₂+3*v₃) (n₂ : 2 ≤ v₁+v₂+v₃)
    (h₂ : v₁+v₂+v₃=2 → v₂=0 ∧ v₃=0) (h₃ : v₁+v₂+v₃=3 → v₃=0)
    (h₄ : v₁+v₂+v₃=4 → v₃≤2) :
    (e:ℚ) - ((v₁:ℚ)+v₂+v₃) + 1 ≤ (v₂:ℚ)/3+2*v₃/3 := by
  rw [rank_from_handshake _ _ _ _ handshake]
  linarith [cubic_degree_budget _ _ _ _ handshake n₂ h₂ h₃ h₄]

/-- Splitting a projected block adds to the vertex count without changing the edge count. -/
theorem projected_rank_le (rank price loss allowance split : ℚ)
    (hprice : rank ≤ price+loss) (hloss : loss ≤ allowance*split) :
    (1-allowance)*split ≤ price-(rank-split) := by linarith

/-- Euler rank is unchanged by deleting equal numbers of vertices and edges, so in
particular by pruning a nonisolated leaf or contracting one subdivision vertex. -/
theorem rank_preserved_equal_deletions (v e c v' e' c' k : ℕ)
    (hv : v=v'+k) (he : e=e'+k) (hc : c=c') :
    (e:ℤ)-(v:ℤ)+(c:ℤ)=(e':ℤ)-(v':ℤ)+(c':ℤ) := by
  subst v e c
  push_cast
  ring

/-- Removing an entire tree component deletes one more vertex than edge and lowers
the component count by one, and so preserves the Euler count. -/
theorem rank_preserved_tree_component (v e c v' e' c' k : ℕ)
    (hv : v=v'+k+1) (he : e=e'+k) (hc : c=c'+1) :
    (e:ℤ)-(v:ℤ)+(c:ℤ)=(e':ℤ)-(v':ℤ)+(c':ℤ) := by
  subst v e c
  push_cast
  ring

def degreePrice (r : ℚ) (d : ℕ) : ℚ :=
  if d ≤ 1 then 0 else if d = 2 then 1/6+r else 1/2+r

theorem degreePrice_monotone (r : ℚ) (hr : 0≤r) : Monotone (degreePrice r) := by
  intro a b hab
  unfold degreePrice
  split_ifs <;> first | omega | norm_num <;> linarith

/-- Price of a minimum-degree-two component, provided the ambient cut is no larger
than the degree-two count of the retained subgraph. -/
theorem v63_component_price (sumR : ℚ) (v₂ v₃ e cut : ℕ)
    (handshake : 2*e=2*v₂+3*v₃) (hcut : cut≤v₂)
    (hbudget : 1 ≤ sumR+(cut:ℚ)/6) :
    (e:ℚ)-((v₂:ℚ)+v₃)+1 ≤ sumR+(v₂:ℚ)/6+v₃/2 := by
  have ha := rank_from_handshake 0 v₂ v₃ e (by simpa using handshake)
  have hc : (cut:ℚ)≤v₂ := by exact_mod_cast hcut
  push_cast at ha
  linarith

theorem v63_strict_component_price (sumR : ℚ) (v₂ v₃ e cut : ℕ)
    (handshake : 2*e=2*v₂+3*v₃) (hcut : cut≤v₂)
    (hbudget : 1 < sumR+(cut:ℚ)/6) :
    (e:ℚ)-((v₂:ℚ)+v₃)+1 < sumR+(v₂:ℚ)/6+v₃/2 := by
  have ha := rank_from_handshake 0 v₂ v₃ e (by simpa using handshake)
  have hc : (cut:ℚ)≤v₂ := by exact_mod_cast hcut
  push_cast at ha
  linarith

theorem v63_projected_splitting (rank price split lost : ℚ)
    (hr : rank ≤ price+lost) (hl : lost ≤ 2/3*split) :
    split/3 ≤ price-(rank-split) := by linarith

end TIR2.Amigo04.Topology
