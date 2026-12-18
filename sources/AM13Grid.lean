import M08V88LiteralRows
import AM11V98MetricBridge

open scoped BigOperators
open Finset Classical
open TIR2.M08.V88
namespace TIR2.AM13.Grid
noncomputable section
set_option linter.unusedSectionVars false
variable {I : Type*} [Fintype I] [DecidableEq I]

def sig (o : I) (x e : I × I) : ZMod 2 :=
  (if x = e then 1 else 0) + (if x = (e.1,o) then 1 else 0) +
  (if x = (o,e.2) then 1 else 0) + (if x = (o,o) then 1 else 0)

def bit (S : Finset (I × I)) (p : I × I) : ZMod 2 := if p ∈ S then 1 else 0

def row (i : I) : Finset (I × I) := AM11.V98.fibres Prod.fst i
def col (j : I) : Finset (I × I) := AM11.V98.fibres Prod.snd j
@[simp] theorem mem_row (i : I) (p : I × I) : p ∈ row i ↔ p.1 = i := AM11.V98.mem_fibres ..
@[simp] theorem mem_col (i : I) (p : I × I) : p ∈ col i ↔ p.2 = i := AM11.V98.mem_fibres ..
theorem char_zero (o : I) (S : Finset (I × I)) (i j : I) :
    (∑ p ∈ S, sig o p (i,j)) = bit S (i,j) + bit S (i,o) + bit S (o,j) + bit S (o,o) := by
  simp [sig,bit,sum_add_distrib,sum_ite_eq']
private theorem twice_zero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide,zero_mul]
private theorem eq_add_of_zero (a b c d : ZMod 2) (h : a+b+c+d=0) :
    a = b + (c+d) := by
  have H (x : ZMod 2) : -x = x := by
    exact (neg_eq_iff_add_eq_zero).2 (twice_zero x)
  apply (eq_neg_of_add_eq_zero_left ?_).trans (H _)
  simpa [add_assoc] using h

/-- Literal zero-syndrome supports are exactly row/column symmetric differences. -/
theorem kernel_iff (o : I) (S : Finset (I × I)) :
    (∀ e, ∑ p ∈ S, sig o p e = 0) ↔
      ∃ U V : Finset I, ∀ i j, (i,j) ∈ S ↔ ((i ∈ U ∧ j ∉ V) ∨ (i ∉ U ∧ j ∈ V)) := by
  classical
  constructor
  · intro h
    let U : Finset I := univ.filter (fun i => (i,o) ∈ S)
    let V : Finset I := univ.filter (fun j => bit S (o,j) + bit S (o,o) = 1)
    refine ⟨U,V,fun i j => ?_⟩
    have H := h (i,j)
    rw [char_zero o S i j] at H
    have K := eq_add_of_zero _ _ _ _ H
    have hv : bit S (o,j) + bit S (o,o) = (if j ∈ V then 1 else 0) := by
      by_cases hj : j ∈ V
      · rw [if_pos hj]; simpa [V] using hj
      · rw [if_neg hj]
        simp [V] at hj
        have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        exact (h01 _).resolve_right hj
    rw [hv] at K
    have hu : i ∈ U ↔ (i,o) ∈ S := by simp [U]
    rw [hu]
    by_cases hij : (i,j) ∈ S <;> by_cases hi : (i,o) ∈ S <;> by_cases hj : j ∈ V <;>
      simp [bit,hij,hi,hj] at K ⊢
  · rintro ⟨U,V,h⟩ ⟨i,j⟩
    rw [char_zero]
    have K (a b : I) : bit S (a,b) = (if a ∈ U then 1 else 0) + (if b ∈ V then 1 else 0) := by
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ V <;> simp [bit,h,ha,hb,twice_zero]
    simp_rw [K]
    rw [show
      (((if i ∈ U then 1 else 0) : ZMod 2) + (if j ∈ V then 1 else 0)) +
      ((if i ∈ U then 1 else 0) + (if o ∈ V then 1 else 0)) +
      ((if o ∈ U then 1 else 0) + (if j ∈ V then 1 else 0)) +
      ((if o ∈ U then 1 else 0) + (if o ∈ V then 1 else 0)) =
      ((if i ∈ U then 1 else 0) + (if i ∈ U then 1 else 0)) +
      ((if j ∈ V then 1 else 0) + (if j ∈ V then 1 else 0)) +
      ((if o ∈ U then 1 else 0) + (if o ∈ U then 1 else 0)) +
      ((if o ∈ V then 1 else 0) + (if o ∈ V then 1 else 0)) by ac_rfl]
    simp [twice_zero]

theorem card_support (S : Finset (I × I)) (U V : Finset I)
    (h : ∀ i j, (i,j) ∈ S ↔ ((i ∈ U ∧ j ∉ V) ∨ (i ∉ U ∧ j ∈ V))) :
    S.card = U.card * (Fintype.card I - V.card) + (Fintype.card I - U.card) * V.card := by
  classical
  have H : S = (U ×ˢ Vᶜ) ∪ (Uᶜ ×ˢ V) := by
    ext ⟨i,j⟩
    simpa [mem_product] using h i j
  have hd : Disjoint (U ×ˢ Vᶜ) (Uᶜ ×ˢ V) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h₁ h₂
    exact (mem_compl.mp (mem_product.mp h₂).1) (mem_product.mp h₁).1
  rw [H,card_union_of_disjoint hd,card_product,card_product,card_compl,card_compl]

theorem support_ge (o : I) (S : Finset (I × I)) (hs : S.Nonempty)
    (hz : ∀ e, ∑ p ∈ S, sig o p e = 0) : Fintype.card I ≤ S.card := by
  classical
  obtain ⟨U,V,h⟩ := (kernel_iff o S).mp hz
  have H (U V : Finset I)
      (h : ∀ i j, (i,j) ∈ S ↔ ((i ∈ U ∧ j ∉ V) ∨ (i ∉ U ∧ j ∈ V)))
      (hab : U.card + V.card ≤ Fintype.card I) : Fintype.card I ≤ S.card := by
    let a := U.card
    let b := V.card
    let r := Fintype.card I
    have na : a ≤ r := card_le_univ _
    have nb : b ≤ r := card_le_univ _
    have hpos : 0 < a+b := by
      obtain ⟨⟨i,j⟩,hp⟩ := hs
      rcases (h _ _).mp hp with h' | h'
      · have : 0 < a := card_pos.mpr ⟨i,h'.1⟩
        omega
      · have : 0 < b := card_pos.mpr ⟨j,h'.2⟩
        omega
    rw [card_support S U V h]
    change r ≤ a*(r-b)+(r-a)*b
    by_cases ha : a = 0
    · rw [ha]; simp only [zero_mul, Nat.sub_zero, zero_add]
      exact Nat.le_mul_of_pos_right _ (by omega)
    · by_cases hb : b = 0
      · rw [hb]; simp only [Nat.sub_zero,mul_zero,add_zero]
        exact Nat.le_mul_of_pos_left _ (by omega)
      · have h₁ : r-b ≤ a*(r-b) := Nat.le_mul_of_pos_left _ (by omega)
        have h₂ : b ≤ (r-a)*b := Nat.le_mul_of_pos_left _ (by omega)
        omega
  by_cases hab : U.card + V.card ≤ Fintype.card I
  · exact H U V h hab
  · apply H Uᶜ Vᶜ
    · intro i j
      rw [h]
      simp only [mem_compl,not_not]
      tauto
    · rw [card_compl,card_compl]
      have hU := card_le_univ U
      have hV := card_le_univ V
      omega

@[simp] theorem card_row (i : I) : (row i).card = Fintype.card I := by
  rw [show row i = ({i} : Finset I) ×ˢ (univ : Finset I) by ext ⟨a,b⟩; simp [eq_comm]]
  simp
@[simp] theorem card_col (i : I) : (col i).card = Fintype.card I := by
  rw [show col i = (univ : Finset I) ×ˢ ({i} : Finset I) by ext ⟨a,b⟩; simp [eq_comm]]
  simp

theorem row_circuit (o i : I) : M08.V85.Circuit (sig o) (row i) := by
  refine ⟨⟨(i,o),by simp⟩,(kernel_iff o _).mpr ⟨{i},∅,by intro a b; simp⟩,?_⟩
  intro A hA hn hz
  apply eq_of_subset_of_card_le hA
  simpa using support_ge o A hn hz

theorem col_circuit (o i : I) : M08.V85.Circuit (sig o) (col i) := by
  refine ⟨⟨(o,i),by simp⟩,(kernel_iff o _).mpr ⟨∅,{i},by intro a b; simp⟩,?_⟩
  intro A hA hn hz
  apply eq_of_subset_of_card_le hA
  simpa using support_ge o A hn hz

theorem lp_upper (o : I) (z : LCols (sig o) → ℝ)
    (hf : LiteralFeasible (sig o) z) : ∑ c, z c ≤ (Fintype.card I : ℝ) := by
  have collate (c : LCols (sig o)) :
      (∑ p : I × I, z c * (if p ∈ c.val then 1 else 0)) = z c * (c.val.card : ℝ) := by
    rw [← mul_sum,Finset.sum_boole]
    simp
  have he : (∑ c, z c * (c.val.card : ℝ)) = (Fintype.card I : ℝ) * Fintype.card I := by
    simp_rw [← collate]
    rw [sum_comm]
    simp only [hf.2.1]; simp [Fintype.card_prod]
  have hi (c : LCols (sig o)) : (Fintype.card I : ℝ) ≤ c.val.card := by
    exact_mod_cast support_ge o c.val c.property.1 c.property.2.1
  have hs : (Fintype.card I : ℝ) * (∑ c, z c) ≤ (Fintype.card I : ℝ) * Fintype.card I := by
    rw [mul_sum,← he]
    exact sum_le_sum (fun c _ => by rw [mul_comm _ (z c)]; exact mul_le_mul_of_nonneg_left (hi c) (hf.1 c))
  letI : Nonempty I := ⟨o⟩
  have hpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  exact (mul_le_mul_left hpos).mp hs

def term (o : I) (c : LCols (sig o)) : ℝ := if (o,o) ∈ c.val then 1 else 0

theorem terminal_unit (o : I) (z : LCols (sig o) → ℝ)
    (hf : LiteralFeasible (sig o) z) : (∑ c, z c * term o c) = 1 :=
  hf.2.1 (o,o)

theorem surj₁ (o : I) : Function.Surjective (Prod.fst : I × I → I) := fun i => ⟨(i,o),rfl⟩
theorem surj₂ (o : I) : Function.Surjective (Prod.snd : I × I → I) := fun i => ⟨(o,i),rfl⟩

def rowEmb (o : I) : I ↪ LCols (sig o) :=
  ⟨fun i => ⟨row i,row_circuit o i⟩,
    fun _ _ h => AM11.V98.fibres_injective Prod.fst (surj₁ o) (congrArg Subtype.val h)⟩
def colEmb (o : I) : I ↪ LCols (sig o) :=
  ⟨fun i => ⟨col i,col_circuit o i⟩,
    fun _ _ h => AM11.V98.fibres_injective Prod.snd (surj₂ o) (congrArg Subtype.val h)⟩

theorem lp_row_attains (o : I) :
    ∃ z, LiteralFeasible (sig o) z ∧ (∑ c,z c) = (Fintype.card I : ℝ) ∧
      (∑ c,z c * term o c) = 1 ∧ ∀ c, z c = (if c ∈ univ.map (rowEmb o) then 1 else 0) := by
  obtain ⟨z,hf,hval,hzi⟩ := witness_partition (sig o) Prod.fst (rowEmb o) mem_row
  exact ⟨z,hf,hval,terminal_unit o z hf,hzi⟩

theorem lp_col_attains (o : I) :
    ∃ z, LiteralFeasible (sig o) z ∧ (∑ c,z c) = (Fintype.card I : ℝ) ∧
      (∑ c,z c * term o c) = 1 ∧ ∀ c, z c = (if c ∈ univ.map (colEmb o) then 1 else 0) := by
  obtain ⟨z,hf,hval,hzi⟩ := witness_partition (sig o) Prod.snd (colEmb o) mem_col
  exact ⟨z,hf,hval,terminal_unit o z hf,hzi⟩

abbrev R (o : I) := AM11.V98.fromOwners Prod.fst o (surj₁ o)
abbrev C (o : I) := AM11.V98.fromOwners Prod.snd o (surj₂ o)

theorem grid_passages (o : I) : (R o).passage = row o ∧ (C o).passage = col o :=
  ⟨AM11.V98.fromOwners_passage .., AM11.V98.fromOwners_passage ..⟩

open TIR2.CP07.V96
theorem closedLeft_le (o : I) (H : Finset (I × I)) :
    (closedLeft Prod.fst o H).card ≤ Fintype.card I - 1 := by
  rw [← card_univ, ← card_erase_of_mem (mem_univ o)]
  refine card_le_card (fun i hi => mem_erase.mpr ⟨?_,mem_univ i⟩)
  simp only [closedLeft,closedRight,mem_filter,mem_univ,true_and] at hi
  exact hi.1
theorem closedRight_le (o : I) (H : Finset (I × I)) :
    (closedRight Prod.snd o H).card ≤ Fintype.card I - 1 := by
  rw [← card_univ, ← card_erase_of_mem (mem_univ o)]
  refine card_le_card (fun i hi => mem_erase.mpr ⟨?_,mem_univ i⟩)
  simp only [closedLeft,closedRight,mem_filter,mem_univ,true_and] at hi
  exact hi.1

theorem radius_grid (o : I) : CP07V98.radius (R o) (C o) = (Fintype.card I - 1 : ℕ) := by
  apply le_antisymm
  · apply CP07V98.radius_le
    intro H
    rw [AM11.V98.count_fromOwners, AM11.V98.count_fromOwners_right, abs_le]
    have h₁ : ((closedLeft Prod.fst o H).card : ℝ) ≤ ((Fintype.card I - 1 : ℕ) : ℝ) := by
      exact_mod_cast closedLeft_le o H
    have h₂ : ((closedRight Prod.snd o H).card : ℝ) ≤ ((Fintype.card I - 1 : ℕ) : ℝ) := by
      exact_mod_cast closedRight_le o H
    constructor <;> linarith
  · let H := col o
    have h₁ : closedLeft Prod.fst o H = univ.erase o := by
      ext i
      have hh : @Finset.filter _ (fun p : I × I => p.1 = i) (Classical.decPred _) H = {(i,o)} := by ext ⟨a,b⟩; simp [H,Prod.mk.injEq,and_comm]
      simp [closedLeft,hh]
    have h₂ : closedRight Prod.snd o H = ∅ := by
      ext i
      by_cases hi : i = o
      · simp [closedRight,hi]
      · have hh : @Finset.filter _ (fun p : I × I => p.2 = i) (Classical.decPred _) H = ∅ := by
          ext ⟨a,b⟩
          simp only [mem_filter,mem_col,not_mem_empty,iff_false]
          rintro ⟨ho,his⟩
          exact hi (his.symm.trans ((mem_col o (a,b)).mp ho))
        simp [closedRight,hh]
    have h := CP07V98.abs_le_radius (R o) (C o) H
    rw [AM11.V98.count_fromOwners,AM11.V98.count_fromOwners_right,h₁,h₂,
      card_erase_of_mem (mem_univ o),card_univ,card_empty,Nat.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg _)] at h
    exact h

/-- The two terminal labels give copies of a single marked occurrence.
    These are not columns from a cubic graph. -/
def terminalFlag (o : I) (_t : Fin 2) (c : LCols (sig o)) : ℝ := term o c

theorem unit_balanced (o : I) (z : LCols (sig o) → ℝ)
    (hf : LiteralFeasible (sig o) z) :
    ∀ t : Fin 2, (∑ c, z c * terminalFlag o t c) = 1 :=
  fun _ => terminal_unit o z hf

theorem unique_row_passage (o : I) (i : I) (t : Fin 2) :
    terminalFlag o t (rowEmb o i) = if i = o then 1 else 0 := by
  change (if (o,o) ∈ row i then (1:ℝ) else 0) = _
  simp [eq_comm (a:=o)]

theorem unique_col_passage (o : I) (i : I) (t : Fin 2) :
    terminalFlag o t (colEmb o i) = if i = o then 1 else 0 := by
  change (if (o,o) ∈ col i then (1:ℝ) else 0) = _
  simp [eq_comm (a:=o)]

/-- prop:grid: a literal rectangle-syndrome model with an optimal
row partition and column partition, identical terminal flag readings,
and radius exactly r-1 over all occurrence masks. -/
theorem manuscript_grid (r : ℕ) (hr : 2 ≤ r) :
    let o : Fin r := ⟨0, by omega⟩
    (∀ z : LCols (sig o) → ℝ, LiteralFeasible (sig o) z → ∑ c, z c ≤ (r : ℝ)) ∧
    (∃ z, LiteralFeasible (sig o) z ∧ (∑ c, z c) = (r : ℝ) ∧
      (∀ t : Fin 2, (∑ c, z c * terminalFlag o t c) = 1) ∧
      ∀ c, z c = (if c ∈ univ.map (rowEmb o) then 1 else 0)) ∧
    (∃ z, LiteralFeasible (sig o) z ∧ (∑ c, z c) = (r : ℝ) ∧
      (∀ t : Fin 2, (∑ c, z c * terminalFlag o t c) = 1) ∧
      ∀ c, z c = (if c ∈ univ.map (colEmb o) then 1 else 0)) ∧
    (∀ i t, terminalFlag o t (rowEmb o i) = if i = o then 1 else 0) ∧
    (∀ i t, terminalFlag o t (colEmb o i) = if i = o then 1 else 0) ∧
    (R o).passage = row o ∧ (C o).passage = col o ∧
    CP07V98.radius (R o) (C o) = (r - 1 : ℕ) := by
  let o : Fin r := ⟨0, by omega⟩
  have H (z : LCols (sig o) → ℝ) (hf : LiteralFeasible (sig o) z) :
      ∑ c, z c ≤ (r : ℝ) := by simpa using lp_upper o z hf
  obtain ⟨z,hz,hval,_,hrow⟩ := lp_row_attains o
  obtain ⟨w,hw,hwval,_,hcol⟩ := lp_col_attains o
  refine ⟨H,⟨z,hz,by simpa using hval,unit_balanced o z hz,hrow⟩,
    ⟨w,hw,by simpa using hwval,unit_balanced o w hw,hcol⟩,
    unique_row_passage o, unique_col_passage o,(grid_passages o).1,(grid_passages o).2,?_⟩
  simpa using radius_grid o

theorem radius_one_example :
    CP07V98.radius (R (0 : Fin 2)) (C (0 : Fin 2)) = 1 := by
  simpa using radius_grid (0 : Fin 2)

theorem radius_three_example :
    CP07V98.radius (R (0 : Fin 4)) (C (0 : Fin 4)) = 3 := by
  simpa using radius_grid (0 : Fin 4)

#print axioms kernel_iff
#print axioms support_ge
#print axioms row_circuit
#print axioms col_circuit
#print axioms lp_upper
#print axioms lp_row_attains
#print axioms lp_col_attains
#print axioms radius_grid
#print axioms manuscript_grid
#print axioms radius_one_example
#print axioms radius_three_example

end
end TIR2.AM13.Grid
