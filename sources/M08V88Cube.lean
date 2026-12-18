import M08V88Mixtures
open scoped BigOperators
namespace TIR2.M08.V88
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def atom (p : ι → ℝ) (i : ι) (b : Bool) : ℝ := if b then p i else 1-p i
def weight (p : ι → ℝ) (b : ι → Bool) : ℝ := ∏ i, atom p i (b i)
def bits (b : ι → Bool) (i : ι) : ℝ := if b i then 1 else 0

theorem weight_nonneg (p : ι → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (b : ι → Bool) :
    0 ≤ weight p b := by
  apply Finset.prod_nonneg
  intro i _
  unfold atom
  split
  · exact h0 i
  · exact sub_nonneg.mpr (h1 i)

theorem weight_sum (p : ι → ℝ) : ∑ b : ι → Bool, weight p b = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [atom, Fintype.sum_bool]

theorem weight_marginal (p : ι → ℝ) (j : ι) :
    ∑ b : ι → Bool, weight p b * bits b j = p j := by
  have aux (b : ι → Bool) :
      weight p b * bits b j =
        ∏ i, (if i = j then atom p i (b i) * bits b i else atom p i (b i)) := by
    unfold weight
    have H := Finset.prod_erase_mul (Finset.univ : Finset ι) (fun i => atom p i (b i)) (Finset.mem_univ j)
    have G := Finset.prod_erase_mul (Finset.univ : Finset ι)
      (fun i => if i = j then atom p i (b i) * bits b i else atom p i (b i)) (Finset.mem_univ j)
    rw [← H, ← G, mul_assoc]
    simp only [if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [ (Finset.mem_erase.mp hi).1 ]
  simp_rw [aux]
  unfold bits
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) => if i = j then atom p i b * (if b then 1 else 0) else atom p i b)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have he : (∏ i ∈ (Finset.univ : Finset ι).erase j,
    ∑ b : Bool, (if i = j then atom p i b * (if b then 1 else 0) else atom p i b)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp [Fintype.sum_bool,atom,(Finset.mem_erase.mp hi).1]
  erw [he]
  simp [atom, Fintype.sum_bool]

theorem hit_cube_exact
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Set E) (convexF : Convex ℝ F) (P : (ι → Bool) → E)
    (hP : ∀ b, P b ∈ F) (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ b i, L i (P b) = bits b i)
    (hbound : ∀ x ∈ F, ∀ i, L i x ∈ Set.Icc (0:ℝ) 1) :
    (fun x i => L i x) '' F = { p | ∀ i, p i ∈ Set.Icc (0:ℝ) 1 } := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hbound x hx
  · intro hp
    let x := ∑ b : ι → Bool, weight p b • P b
    have hp' : ∀ i, p i ∈ Set.Icc (0:ℝ) 1 := hp
    refine ⟨x,convexF.sum_mem (fun b _ => weight_nonneg p (fun i => (hp' i).1) (fun i => (hp' i).2) b)
      (weight_sum p) (fun b _ => hP b), ?_⟩
    funext j
    simp only [x, map_sum, map_smul, smul_eq_mul, hL]
    exact weight_marginal p j

theorem distinct_vertices {E : Type*} (P : (ι → Bool) → E) (L : E → ι → ℝ)
    (h : ∀ b i, L (P b) i = bits b i) : Function.Injective P := by
  intro a b hab
  funext j
  have hj : bits a j = bits b j := by rw [← h, ← h, hab]
  cases ha : a j <;> cases hb : b j <;> simp_all [bits]

end
end TIR2.M08.V88
