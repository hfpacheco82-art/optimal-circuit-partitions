import TIR3DiamondArticle
import TIR3K4Statement

open scoped Classical BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge TIR2.M08.V88
open TIR3.DiamondGraph TIR3.DiamondCircuits TIR3.DiamondCatalogue TIR3.DiamondLPCore
open TIR3.DiamondPhysicalLP TIR3.DiamondArticle TIR3.DiamondActive
namespace TIR3.DiamondIteration
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

noncomputable def countAt {I : Type*} [Fintype I] (z : I → ℝ) (v : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => z i = v)).card

theorem countAt_push {I J : Type*} [Fintype I] [Fintype J] (I₁ : I ⊕ Fin 4 ↪ J)
    (z : I → ℝ) (v : ℝ) (nv : v ≠ 0) :
    countAt (push I₁ z) v = countAt z v + if v = 1 then 4 else 0 := by
  classical
  have H : ((Finset.univ : Finset (I ⊕ Fin 4)).filter
      (fun i => Sum.elim z (fun _ => (1:ℝ)) i = v)).map I₁ =
      (Finset.univ.filter (fun j => push I₁ z j = v)) := by
    ext j
    rw [Finset.mem_map]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      simpa only [push_in] using hi
    · intro H
      by_cases J : j ∈ Set.range I₁
      · obtain ⟨i,rfl⟩ := J
        exact ⟨i,by simpa only [push_in] using H,rfl⟩
      · exact (nv (H.symm.trans (push_supported I₁ z j J))).elim
  rw [countAt,← H,Finset.card_map,Finset.card_filter,Fintype.sum_sum_type]
  rw [countAt,Finset.card_filter]
  by_cases h : v = 1 <;> simp [h,eq_comm]

theorem push_values {I J : Type*} [Fintype I] [Fintype J] (I₁ : I ⊕ Fin 4 ↪ J)
    (z : I → ℝ) (h : ∀ i, z i = 0 ∨ z i = 1/3 ∨ z i = 1) :
    ∀ j, push I₁ z j = 0 ∨ push I₁ z j = 1/3 ∨ push I₁ z j = 1 := by
  intro j
  by_cases e : j ∈ Set.range I₁
  · obtain ⟨i,rfl⟩ := e
    cases i with
    | inl i => simpa [push_in] using h i
    | inr a => simp [push_in]
  · exact .inl (push_supported I₁ z j e)

structure Stage (k : ℕ) where
  V : Type
  E : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  [fE : Fintype E]
  [dE : DecidableEq E]
  G : Network V E
  L : Labelling G
  q : E
  e : E
  s : V
  t : V
  u : V
  v : V
  st : s ≠ t
  uv : u ≠ v
  hq : G.ends q = {s,t}
  he : G.ends e = {u,v}
  qe : q ≠ e
  bc : Biconn (Adjacent G)
  z : LCols (openSig L q) → ℝ
  zopt : FullOptimal L q s t z
  zext : FullExtreme L q s t z
  mass : activeAt L q e u z = 1
  order : Fintype.card V = 4 + 4*k
  value : ∑ c, z c = 5 + 4*(k : ℝ)
  third : countAt z (1/3) = 15
  one : countAt z 1 = 4*k
  weights : ∀ c, z c = 0 ∨ z c = 1/3 ∨ z c = 1

open TIR3.K4Geometry TIR3.K4FullLP TIR3.K4Arithmetic
open TIR2V106Data TIR2V106MinimalRank TIR2V106Witness

theorem k4_active_all (i : Fin 6) :
    let a : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
    activeAt label 0 i (a i) z = 1 := by
  intro a
  rw [activeAt,sum_support]
  refine Eq.trans ?_ (active_masses i)
  apply Finset.sum_congr rfl
  intro j _
  have H : ∀ (i : Fin 6) (j : Fin 15),
      ((∑ p ∈ support j, halfSig label (![0,0,0,1,1,2] i) i p) = 1) ↔
        parity (leftIncidences i) (masks[j.val]!) = 1 := by
    intro i j; fin_cases i <;> decide +revert
  change zStar j * (if (∑ p ∈ support j, halfSig label (a i) i p) = 1 then 1 else 0) = _
  change zStar j * (if (∑ p ∈ support j, halfSig label (![0,0,0,1,1,2] i) i p) = 1 then 1 else 0) = _
  simp [H i j,mul_ite]

noncomputable def base : Stage 0 where
  V := Fin 4
  E := Fin 6
  G := k4
  L := label
  q := 0
  e := 1
  s := 0
  t := 1
  u := 0
  v := 2
  st := by decide
  uv := by decide
  hq := by decide
  he := by decide
  qe := by decide
  bc := biconnected
  z := z
  zopt := ⟨⟨feasible,terminalLeft,terminalRight⟩,fun y h => optimal y h.1 h.2.1 h.2.2⟩
  zext := ⟨⟨feasible,terminalLeft,terminalRight⟩,fun x y a ap a1 xf yf h => extremal x y a ap a1 xf.1 yf.1 h⟩
  mass := k4_active_all 1
  order := by simp
  value := by simpa using TIR3.K4FullLP.value
  third := by
    have H : Finset.univ.filter (fun c => z c = 1/3) = Finset.univ.filter (fun c => 0 < z c) := by
      ext c
      by_cases h : c ∈ listed <;> simp [z,h] <;> norm_num
    rw [countAt,H,count_positive]
  one := by
    have H : (Finset.univ.filter (fun c => z c = 1)) = ∅ := by
      ext c
      by_cases h : c ∈ listed <;> simp [z,h] <;> norm_num
    rw [countAt,H]
    simp
  weights := by
    intro c
    by_cases h : c ∈ listed <;> simp [z,h]

noncomputable def step {k : ℕ} (A : Stage k) : Stage (k+1) := by
  letI := A.fV
  letI := A.dV
  letI := A.fE
  letI := A.dE
  let z' := liftWeights A.L A.uv A.he A.qe A.z
  have spec := proposition_10_2 A.L A.uv A.he A.qe A.st A.hq A.bc A.z A.zopt A.mass
  refine {
    V := VX A.V, E := EX A.e,
    G := expand A.e A.u A.v A.L A.uv A.he, L := L₂ A.L A.uv A.he,
    q := opening A.q A.qe, e := internal A.e, s := .inl A.s, t := .inl A.t, u := .inr 2, v := .inr 3,
    st := fun H => A.st (Sum.inl.inj H), uv := fun H => (by decide : (2:Fin 4) ≠ 3) (Sum.inr.inj H),
    hq := opening_end A.L A.uv A.he A.qe A.hq,
    he := internal_ends A.L A.uv A.he,
    qe := (internal_nonopening A.qe).symm,
    bc := TIR3.DiamondConnected.expanded_biconnected A.L A.uv A.he A.bc,
    z := z', zopt := spec.1, zext := spec.2.1 A.zext, mass := spec.2.2.2.2,
    order := ?_, value := ?_, third := ?_, one := ?_, weights := ?_ }
  · rw [Fintype.card_sum,Fintype.card_fin,A.order]
    omega
  · rw [objective_lift,A.value,Nat.cast_add,Nat.cast_one]
    ring
  · change countAt (push (index A.L A.uv A.he A.qe) A.z) (1/3) = 15
    rw [countAt_push _ _ _ (by norm_num),A.third,if_neg (by norm_num : (1:ℝ)/3 ≠ 1),add_zero]
  · change countAt (push (index A.L A.uv A.he A.qe) A.z) 1 = 4 * (k+1)
    rw [countAt_push _ _ _ one_ne_zero,A.one,if_pos rfl]
    omega
  · exact push_values (index A.L A.uv A.he A.qe) A.z A.weights

noncomputable def witness : (k : ℕ) → Stage k
  | 0 => base
  | k+1 => step (witness k)

theorem infinite_family (k : ℕ) : Nonempty (Stage k) := ⟨witness k⟩

end TIR3.DiamondIteration

#print axioms TIR3.DiamondIteration.k4_active_all
#print axioms TIR3.DiamondIteration.infinite_family
