import M05V70Real
import M05V70Attainment
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {G : Network V E} (L : Labelling G)

noncomputable section

def LPFeasible (m : C → V → Mask) (z : C → ℝ) : Prop :=
  (∀ c, 0 ≤ z c) ∧
  (∀ p : V × Fin 4, (∑ c, z c * (if p∈pointColumn m c then 1 else 0))=1) ∧
  ∀ H : Finset (V × Fin 4), Odd H.card →
    1 ≤ ∑ c, z c * (if Odd (H ∩ pointColumn m c).card then 1 else 0)

theorem LPFeasible.aggregate {m : C → V → Mask} {z : C → ℝ} (h : LPFeasible m z) :
    (∀ v, (∑ c, z c * (k (m c v):ℝ))=3) ∧
    (∀ v, (∑ c, z c * (s (m c v):ℝ))=1) := by
  constructor
  · intro v
    have H₀ := h.2.1 (v,0)
    have H₁ := h.2.1 (v,1)
    have H₂ := h.2.1 (v,2)
    simp only [pointColumn,Finset.mem_filter,Finset.mem_univ,true_and] at H₀ H₁ H₂
    have h0 (x : Mask) : (if selected x 0 then (1:ℝ) else 0) = (x.1.toNat:ℝ) := by
      cases h' : x.1 <;> simp [selected,h']
    have h1 (x : Mask) : (if selected x 1 then (1:ℝ) else 0) = (x.2.1.toNat:ℝ) := by
      cases h' : x.2.1 <;> simp [selected,h']
    have h2 (x : Mask) : (if selected x 2 then (1:ℝ) else 0) = (x.2.2.1.toNat:ℝ) := by
      cases h' : x.2.2.1 <;> simp [selected,h']
    simp only [h0] at H₀
    simp only [h1] at H₁
    simp only [h2] at H₂
    unfold k
    push_cast
    simp_rw [mul_add,Finset.sum_add_distrib,H₀,H₁,H₂]
    norm_num
  · intro v
    have H := h.2.1 (v,3)
    have h3 (x : Mask) : (if selected x 3 then (1:ℝ) else 0) = (s x:ℝ) := by
      cases h' : x.2.2.2 <;> simp [selected,s,h']
    simpa only [pointColumn,Finset.mem_filter,Finset.mem_univ,true_and,h3] using H

theorem real_value_bound (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hf : LPFeasible m z)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q) :
    (∑ c, z c) ≤ (Fintype.card V:ℝ) + ∑ v, (q v:ℝ) := by
  exact RealLP.real_global_upper m z L q hmin hf.1 hq hb
    hf.aggregate.1 hf.aggregate.2 hf.2.2

theorem partition_lower_actual (m : C → V → Mask)
    (part : Option V ↪ C) (hpart : ∀ a, m (part a) = partitionCols a) :
    ∃ z : C → ℝ, LPFeasible m z ∧ (∑ c, z c) = (Fintype.card V:ℝ)+1 := by
  classical
  let z : C → ℝ := fun c => if c∈Finset.univ.image part then 1 else 0
  have H (f : C → ℝ) : ∑ c, z c * f c = ∑ a : Option V, f (part a) := by
    simp only [z,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun c => c ∈ Finset.univ.image part) =
      Finset.univ.image part by ext c; simp]
    exact Finset.sum_image fun a ha b hb he => part.injective he
  refine ⟨z,⟨fun c => by simp [z]; split_ifs <;> norm_num,?_⟩,?_⟩
  · constructor
    · intro p
      rw [H]
      simpa only [pointColumn,hpart] using degreePartition p
    · intro A hA
      rw [H]
      simpa only [pointColumn,hpart] using oddPartition A hA
  · have H' := H (fun _ => 1)
    simp at H' ⊢
    exact H'

theorem exact_at_one_total_budget (m : C → V → Mask) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hr : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q)
    (hq : (∑ v, q v)=1) (part : Option V ↪ C)
    (hpart : ∀ a, m (part a) = partitionCols a) :
    ∃ z : C → ℝ, LPFeasible m z ∧ (∑ c, z c)=(Fintype.card V:ℝ)+1 ∧
      ∀ z' : C → ℝ, LPFeasible m z' → (∑ c, z' c) ≤ ∑ c, z c := by
  obtain ⟨z,hz,hval⟩ := partition_lower_actual m part hpart
  refine ⟨z,hz,hval,?_⟩
  intro z' hz'
  rw [hval]
  have H := real_value_bound L m z' q hmin hz' hr hb
  have hh : (∑ v, (q v:ℝ))=1 := by
    have hh' : ((∑ v, q v : ℚ):ℝ)=1 := by simp [hq]
    exact_mod_cast hh'
  rwa [hh] at H

end
end TIR2.Amigo05.V70
