import AM13ArticleMain
import AM13Equil
import AM13PassParity

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99.AM11 TIR2.V87.AM13 TIR2.CP07.V96
open TIR2.V80 TIR2.V88.Separators TIR2.M08.V88

namespace TIR2.AM13
noncomputable section
set_option linter.unusedSectionVars false

variable {V E A B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {G : Network V E} (L : Labelling G) (e : E) (s t : V)
variable (p : Pt V → A) (q : Pt V → B) (a : A) (b : B)

def halfWeight (x : V) (c : LCols (openSig L e)) : ℝ :=
  if (∑ o ∈ c.val, halfSig L x e o) = 1 then 1 else 0

def UnitBalanced (x : V) {X : Type*} [DecidableEq X] (h : X → LCols (openSig L e)) (u : X) : Prop :=
  ∀ i, (∑ o ∈ (h i).val, halfSig L x e o) = if i = u then 1 else 0

theorem article_component_equilibrium (hst : s ≠ t) (hend : G.ends e = {s,t})
    (bc : Biconn (Adjacent G))
    (C : A → LCols (openSig L e)) (D : B → LCols (openSig L e))
    (hC : ∀ i o, o ∈ (C i).val ↔ p o = i)
    (hD : ∀ i o, o ∈ (D i).val ↔ q o = i)
    (hCs : UnitBalanced L e s C a) (hCt : UnitBalanced L e t C a)
    (hDs : UnitBalanced L e s D b) (hDt : UnitBalanced L e t D b)
    (hA : Fintype.card A = Fintype.card V + 1) (hB : Fintype.card B = Fintype.card V + 1) :
    overlapComponent p q (.inl a) = overlapComponent p q (.inr b) ∧
      ∀ c : OverlapComponents p q, (componentCounts p q a b c).left = (componentCounts p q a b c).right := by
  classical
  let dL (c : OverlapComponents p q) (i : A) : Bool := decide (overlapComponent p q (.inl i) = c)
  let dR (c : OverlapComponents p q) (j : B) : Bool := decide (overlapComponent p q (.inr j) = c)
  have align (c : OverlapComponents p q) (o : Pt V) : dL c (p o) = dR c (q o) := by
    apply Bool.eq_iff_iff.mpr
    simp only [dL,dR,decide_eq_true_eq]
    exact CP07V98.overlap_component_aligned p q c o
  have FL (i) : (Finset.univ.filter (p · = i)) = (C i).val := by ext o; simp [hC]
  have FR (j) : (Finset.univ.filter (q · = j)) = (D j).val := by ext o; simp [hD]
  have sel (c : OverlapComponents p q) : dL c a = dR c b :=
    CP07V98.passages_same_component p q (dL c) (dR c) (align c) a b (halfSig L s e)
      (fun i => FL i ▸ hCs i) (fun j => FR j ▸ hDs j)
  have same : overlapComponent p q (.inl a) = overlapComponent p q (.inr b) := by
    have H := sel (overlapComponent p q (.inl a))
    simpa [dL,dR,eq_comm] using H
  refine ⟨same,fun c => ?_⟩
  have fL (x) (h : UnitBalanced L e x C a) (i : A) : halfWeight L e x (C i) = if i = a then 1 else 0 := by
    unfold halfWeight; rw [h]; split <;> simp
  have fR (x) (h : UnitBalanced L e x D b) (i : B) : halfWeight L e x (D i) = if i = b then 1 else 0 := by
    unfold halfWeight; rw [h]; split <;> simp
  have hb := CP07V98.literal_component_balance_two p q (dL c) (dR c) (openSig L e)
    (align c) C D hC hD (hA.trans hB.symm) a b (sel c) (halfWeight L e s) (halfWeight L e t)
    (fL s hCs) (fR s hDs) (fL t hCt) (fR t hDt) (by
      intro z hz hzs hzt
      have H := (arbitrary_labelling_optimum L e hst hend bc).1 z hz hzs hzt
      rw [hA,Nat.cast_add,Nat.cast_one]
      exact H)
  have hcard : (AM11.V98.lefts p q c).card = (AM11.V98.rights p q c).card := by
    simpa [Fintype.card_subtype,AM11.V98.lefts,AM11.V98.rights,dL,dR] using hb
  rw [AM11.V98.count_left,AM11.V98.count_right,hcard,same]

local instance : DecidableEq (OverlapComponents p q) := Classical.decEq _
local instance : Fintype (OverlapComponents p q) :=
  Fintype.ofSurjective (overlapComponent p q) Quotient.mk''_surjective

theorem article_observation_spectrum (hst : s ≠ t) (hend : G.ends e = {s,t})
    (bc : Biconn (Adjacent G))
    (C : A → LCols (openSig L e)) (D : B → LCols (openSig L e))
    (hC : ∀ i o, o ∈ (C i).val ↔ p o = i)
    (hD : ∀ i o, o ∈ (D i).val ↔ q o = i)
    (hCs : UnitBalanced L e s C a) (hCt : UnitBalanced L e t C a)
    (hDs : UnitBalanced L e s D b) (hDt : UnitBalanced L e t D b)
    (hA : Fintype.card A = Fintype.card V + 1) (hB : Fintype.card B = Fintype.card V + 1) :
    let R : ℕ := ∑ c : OverlapComponents p q, AM11.V98.cap p q a b c
    (∃ (hp : Function.Surjective p) (hq : Function.Surjective q),
      CP07V98.radius (AM11.V98.fromOwners p a hp) (AM11.V98.fromOwners q b hq) = R) ∧
    ∀ z : ℤ, (∃ H, obsDiff p q a b H = z) ↔
      if (∀ o, p o = a ↔ q o = b) then EvenI R R z else I R R z := by
  classical
  obtain ⟨_,bal⟩ := article_component_equilibrium L e s t p q a b hst hend bc C D hC hD hCs hCt hDs hDt hA hB
  have hp : Function.Surjective p := fun i =>
    let ⟨o,ho⟩ := (C i).property.1
    ⟨o,(hC i o).mp ho⟩
  have hq : Function.Surjective q := fun i =>
    let ⟨o,ho⟩ := (D i).property.1
    ⟨o,(hD i o).mp ho⟩
  refine ⟨⟨hp,hq,AM11.V98.balanced_radius_fromOwners p q a b hp hq bal⟩,fun z => ?_⟩
  let cs := (Finset.univ.toList : List (OverlapComponents p q)).map (componentCounts p q a b)
  have eqAB : totalA cs = totalB cs := by
    have H (c : OverlapComponents p q) : (componentCounts p q a b c).A =
        (componentCounts p q a b c).B := by
      simp only [ComponentCounts.A,ComponentCounts.B,bal c]
    simp only [cs,totalA,totalB,List.map_map,Function.comp_def,H]
  change (∃ H, obsDiff p q a b H = z) ↔ if _ then EvenI _ _ _ else I _ _ _
  rw [← AM11.V98.totalA_eq_sum p q a b]
  have H := literal_closed_difference_spectrum p q a b z
  dsimp only at H
  dsimp [cs] at eqAB
  rw [← eqAB] at H
  by_cases hh : ∀ o, p o = a ↔ q o = b <;> simpa [obsDiff,hh] using H

theorem article_radius_formula
    (same : overlapComponent p q (.inl a) = overlapComponent p q (.inr b)) :
    let root := overlapComponent p q (.inl a)
    (∑ c : OverlapComponents p q, AM11.V98.cap p q a b c) =
      (componentCounts p q a b root).left +
      ∑ c ∈ Finset.univ.erase root, 2 * ((componentCounts p q a b c).left / 2) := by
  classical
  let root : OverlapComponents p q := overlapComponent p q (.inl a)
  have f (c : OverlapComponents p q) :
      (componentCounts p q a b c).free = true ↔ root = c := by
    rw [AM11.V98.count_free]
    change root = c ∨ _ = c ↔ _
    rw [← same,or_self_iff]
  have atRoot : AM11.V98.cap p q a b root = (componentCounts p q a b root).left := by
    simp [AM11.V98.cap,ComponentCounts.A,(f root).mpr rfl]
  have offRoot (c : OverlapComponents p q) (hc : c ∈ Finset.univ.erase root) :
      AM11.V98.cap p q a b c = 2 * ((componentCounts p q a b c).left / 2) := by
    have H := (Finset.mem_erase.mp hc).1
    have hF : (componentCounts p q a b c).free ≠ true := fun h => H ((f c).mp h).symm
    simp [AM11.V98.cap,ComponentCounts.A,hF,evenDown]
  dsimp only
  change _ = _ + ∑ c ∈ Finset.univ.erase root, _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ root),atRoot,add_comm]
  congr 1
  exact Finset.sum_congr rfl offRoot

#print axioms article_radius_formula

#print axioms article_component_equilibrium
#print axioms article_observation_spectrum
end
end TIR2.AM13
