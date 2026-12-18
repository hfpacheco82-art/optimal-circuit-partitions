import TIR3TreeRegionGeometry
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators Classical
open TIR2.V88.Separators TIR3.TreeRegionGeometry

namespace TIR3.PathGeometry
set_option linter.unusedSectionVars false

def path (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := by intro a b; tauto
  loopless := by intro a h; omega

theorem upper_reach {n : ℕ} (a b : Fin n) (ab : a ≤ b) :
    Relation.ReflTransGen (Link (path n).Adj (fun c => a ≤ c ∧ c ≤ b)) a b := by
  let P (c : Fin n) := a ≤ c ∧ c ≤ b
  have H (k : ℕ) : ∀ c : Fin n, a ≤ c → c ≤ b → c.val - a.val = k →
      Relation.ReflTransGen (Link (path n).Adj P) a c := by
    induction k with
    | zero =>
      intro c ac cb e
      have hh : c = a := Fin.ext (by change a.val ≤ c.val at ac; omega)
      subst c
      exact .refl
    | succ k ih =>
      intro c ac cb e
      let d : Fin n := ⟨c.val - 1,by omega⟩
      have ad : a ≤ d := by change a.val ≤ c.val - 1; omega
      have dc : d ≤ c := by change c.val - 1 ≤ c.val; omega
      have ed : d.val - a.val = k := by change c.val - 1 - a.val = k; omega
      refine (ih d ad (dc.trans cb) ed).tail ⟨⟨ad,dc.trans cb⟩,⟨ac,cb⟩,.inl ?_⟩
      change c.val - 1 + 1 = c.val
      omega
  exact H _ b ab le_rfl rfl

theorem interval_connected {n : ℕ} (a b : Fin n) :
    Conn (path n).Adj (· ∈ Finset.Icc a b) := by
  intro u v hu hv
  obtain ⟨au,ub⟩ := Finset.mem_Icc.mp hu
  obtain ⟨av,vb⟩ := Finset.mem_Icc.mp hv
  let P (c : Fin n) := c ∈ Finset.Icc a b
  have H (c : Fin n) (ac : a ≤ c) (cb : c ≤ b) :
      Relation.ReflTransGen (Link (path n).Adj P) a c :=
    link_mono (path n).Adj (fun d hd => Finset.mem_Icc.mpr ⟨hd.1,hd.2.trans cb⟩) (upper_reach a c ac)
  exact (reach_symm (path n).Adj (path n).symm (H u au ub)).trans (H v av vb)

theorem convex_region {n : ℕ} (R : Region (path n)) (a b c : Fin n)
    (ha : a ∈ R.val) (hb : b ∈ R.val) (ac : a ≤ c) (cb : c ≤ b) : c ∈ R.val := by
  by_contra hn
  have al : a.val < c.val := lt_of_le_of_ne ac (fun e => hn ((Fin.ext e) ▸ ha))
  have bl : c.val ≤ b.val := cb
  have H := R.property.2 a b ha hb
  have E := reach_closed (path n).Adj H (Q := fun v => v.val < c.val) al (by
    rintro u v ⟨hu,hv,adj⟩ hlu
    have vn : v.val ≠ c.val := fun e => hn ((Fin.ext e) ▸ hv)
    change u.val + 1 = v.val ∨ v.val + 1 = u.val at adj
    omega)
  omega

noncomputable def interval {n : ℕ} (z : Σ b : Fin n, {a : Fin n // a ≤ b}) :
    Region (path n) :=
  ⟨Finset.Icc z.2.val z.1, ⟨z.2.val,Finset.mem_Icc.mpr ⟨le_rfl,z.2.property⟩⟩,
    interval_connected _ _⟩

theorem endpoints {n : ℕ} (R : Region (path n)) :
    R.val = Finset.Icc (R.val.min' R.property.1) (R.val.max' R.property.1) := by
  ext c
  rw [Finset.mem_Icc]
  constructor
  · intro h
    exact ⟨Finset.min'_le _ _ h,Finset.le_max' _ _ h⟩
  · rintro ⟨h₁,h₂⟩
    exact convex_region R _ _ _ (Finset.min'_mem _ _) (Finset.max'_mem _ _) h₁ h₂

theorem interval_surjective (n : ℕ) : Function.Surjective (@interval n) := by
  intro R
  let a := R.val.min' R.property.1
  let b := R.val.max' R.property.1
  exact ⟨⟨b,⟨a,Finset.min'_le _ _ (Finset.max'_mem _ _)⟩⟩,Subtype.ext (endpoints R).symm⟩

theorem interval_injective (n : ℕ) : Function.Injective (@interval n) := by
  rintro ⟨b,a,ab⟩ ⟨d,c,cd⟩ h
  have E : Finset.Icc a b = Finset.Icc c d := congrArg Subtype.val h
  have a_mem : a ∈ Finset.Icc c d := E ▸ Finset.mem_Icc.mpr ⟨le_rfl,ab⟩
  have c_mem : c ∈ Finset.Icc a b := E.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl,cd⟩
  have b_mem : b ∈ Finset.Icc c d := E ▸ Finset.mem_Icc.mpr ⟨ab,le_rfl⟩
  have d_mem : d ∈ Finset.Icc a b := E.symm ▸ Finset.mem_Icc.mpr ⟨cd,le_rfl⟩
  have bd := le_antisymm (Finset.mem_Icc.mp b_mem).2 (Finset.mem_Icc.mp d_mem).2
  have ac := le_antisymm (Finset.mem_Icc.mp c_mem).1 (Finset.mem_Icc.mp a_mem).1
  subst d; subst c; rfl

theorem region_card_sum (n : ℕ) :
    Fintype.card (Region (path n)) = ∑ b : Fin n, (b.val + 1) := by
  rw [← Fintype.card_congr (Equiv.ofBijective interval ⟨interval_injective n,interval_surjective n⟩)]
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Set.Iic b) = b.val + 1
  rw [Nat.card_eq_fintype_card]
  simp

theorem region_card_double (n : ℕ) :
    2 * Fintype.card (Region (path n)) = n * (n + 1) := by
  simp_rw [region_card_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change 2 * ((∑ b : Fin n, (b.val + 1)) + (n + 1)) = (n+1)*(n+1+1)
    rw [Nat.mul_add,ih]
    ring

theorem path_dimension (m : ℕ) :
    Module.finrank ℝ (vectorSpan ℝ (Q (path (m + 1)))) = m * (m + 1) / 2 := by
  rw [region_dimension,Fintype.card_fin]
  have H := region_card_double (m+1)
  have E : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  omega

end TIR3.PathGeometry

#print axioms TIR3.PathGeometry.path_dimension
