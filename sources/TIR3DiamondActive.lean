import TIR3DiamondPhysicalLP

open scoped Classical BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge TIR2.M08.V88
open TIR3.DiamondGraph TIR3.DiamondParity TIR3.DiamondSignatures TIR3.DiamondCircuits
open TIR3.DiamondCatalogue TIR3.DiamondLPCore TIR3.DiamondPhysicalLP
namespace TIR3.DiamondActive
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {e : E} {u v : V} (L : Labelling G)
variable (uv : u ≠ v) (he : G.ends e = {u,v})
variable {q : E} (qe : q ≠ e)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

def internal (e : E) : EX e := .inr 6

theorem internal_ends :
    (expand e u v L uv he).ends (internal e) = {Sum.inr 2,Sum.inr 3} := by
  change edge u v 6 = _
  simp [edge,tips]

theorem internal_nonopening : internal e ≠ opening q qe := by simp [internal,opening]

noncomputable def cd (p : VX V × Fin 4) : ZMod 2 :=
  halfSig (L₂ L uv he) (.inr 2) (internal e) p

theorem cd_old (p : Old V) : cd L uv he (tag (.inl p)) = 0 := by simp [cd,halfSig]

theorem cd_star (p : New) (hp : p ∈ stars) :
    cd L uv he (tag (.inr p)) = if p.1 = 2 then 1 else 0 := by
  obtain ⟨a,i⟩ := p
  have E := (mem_stars _).mp hp
  change i = 3 at E
  subst i
  by_cases h : a = 2
  · subst a
    have g := new_star L uv he 2 6
    have H : 2 ∈ newEnds 6 := by decide
    simpa only [H,cd,halfSig,tag_inr,if_true] using g
  · simp [cd,halfSig,h]

def cd_local (p : New) : ZMod 2 :=
  if p.1 = 2 then if p.2 = 3 then 1 else
    if newPorts 2 ⟨p.2.val % 3,Nat.mod_lt _ (by decide)⟩ = 6 then 0 else 1
  else 0

theorem cd_new (p : New) : cd L uv he (tag (.inr p)) = cd_local p := by
  obtain ⟨i,j⟩ := p
  by_cases h : i = 2
  · subst i
    have H : Sum.inr (2:Fin 4) ∈ (expand e u v L uv he).ends (internal e) := by rw [internal_ends]; simp
    change Sum.inr (2:Fin 4) ∈ (expand e u v L uv he).ends (.inr (6 : Fin 7)) at H
    simp [cd,cd_local,halfSig,signature,tag_inr,H,L₂,expandLabels,internal,chart]
  · simp only [cd,cd_local,halfSig,tag_inr,Sum.inr.injEq,h,if_false]

theorem cd_trio (k : Fin 4) : ∑ p ∈ trio k, cd L uv he (tag (.inr p)) = 0 := by
  have E : ∀ k : Fin 4, ∑ p ∈ trio k, cd_local p = 0 := by decide
  simp only [cd_new,E]

theorem cd_all_stars : ∑ p ∈ stars, cd L uv he (tag (.inr p)) = 1 := by
  have E : ∑ p ∈ stars, cd_local p = 1 := by decide
  simpa only [cd_new] using E

theorem active_lift (z : LCols (openSig L q) → ℝ) :
    activeAt (L₂ L uv he) (opening q qe) (internal e) (Sum.inr 2)
      (liftWeights L uv he qe z) = activeAt L q e u z := by
  unfold activeAt liftWeights
  rw [sum_push]
  have H (A : Finset (Old V)) (B : Finset New) :
      (∑ p ∈ (A.disjSum B).map tag.toEmbedding, cd L uv he p) = ∑ p ∈ B, cd L uv he (tag (.inr p)) := by
    rw [Finset.sum_map,Finset.sum_disj_sum]
    simp only [Equiv.toEmbedding_apply,cd_old,Finset.sum_const_zero,zero_add]
  have X (i : LCols (openSig L q)) :
      (∑ p ∈ (index L uv he qe (.inl i)).val, cd L uv he p) = ∑ p ∈ i.val, halfSig L u e p := by
    change (∑ p ∈ (lift (activating (e := e) L u) i.val).map tag.toEmbedding, cd L uv he p) = _
    rw [lift,H,half_as_hit]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (hit (activating (e := e) L u) i.val) with z0|z1
    · simp [z0]
    · rw [if_pos z1,z1]
      exact cd_all_stars L uv he
  have Y (a : Fin 4) :
      (∑ p ∈ (index L uv he qe (.inr a)).val, cd L uv he p) = 0 :=
    (H _ _).trans (cd_trio L uv he _)
  change ((∑ i, z i * (if (∑ p ∈ (index L uv he qe (.inl i)).val, cd L uv he p) = 1 then 1 else 0)) +
      ∑ a, (if (∑ p ∈ (index L uv he qe (.inr a)).val, cd L uv he p) = 1 then 1 else 0)) = _
  simp [X,Y,show (0 : ZMod 2) ≠ 1 by decide]

end TIR3.DiamondActive

#print axioms TIR3.DiamondActive.active_lift
