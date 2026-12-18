import TIR3PhysicalTreeMixture

open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR3.PhysicalPortGraph TIR3.ExactLocalPieces

namespace TIR3.NonunitaryMasks
variable {V E J K : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (L : Labelling G)
set_option linter.unusedSectionVars false

theorem trio_mask (v : V) : TMask v = singleTrio v := by
  funext u
  by_cases h : u = v <;> simp [TMask,singleTrio,h,trio,cornerTrio]

theorem trio_points (u v : V) (k : Fin 4) :
    (v,k) ∈ toPointSet (singleTrio u) ↔ v = u ∧ k ≠ 3 := by
  rw [← trio_mask,mem_toPointSet]
  by_cases h : v = u
  · have H : ∀ j : Fin 4, selected trio j = true ↔ j ≠ 3 := by decide
    simp [TMask,h,H]
  · have H : ∀ j : Fin 4, selected zeroMask j = false := by decide
    simp [TMask,h,H]

noncomputable def residual (a : J) : Finset (V × Fin 4) :=
  toPointSet (DMask (M := M) (fromLabelling L) (netSym (G := G)) a)

theorem residual_mem (a : J) (v : V) (k : Fin 4) :
    (v,k) ∈ residual M L a ↔
      ∃ h : Endpoint M a v, k = 3 ∨ k = (spliceIdx (fromLabelling L) (netSym (G := G)) a v h).castSucc := by
  classical
  rw [residual,mem_toPointSet]
  by_cases h : Endpoint M a v
  · rw [DMask_here _ _ _ _ h]
    have H : ∀ j : Fin 3, ∀ k : Fin 4, selected (dlocal j) k = true ↔ k = 3 ∨ k = j.castSucc := by
      decide
    rw [H]
    exact ⟨fun g => ⟨h,g⟩,fun ⟨_,g⟩ => g⟩
  · have H : ∀ j : Fin 4, selected zeroMask j = false := by decide
    simp [DMask_off _ _ _ _ h,H,h]

theorem residual_star (a : J) (v : V) :
    (v,3) ∈ residual M L a ↔ Endpoint M a v := by simp [residual_mem]

theorem residual_transport (N : SplitSpec (I := K) (Adjacent G)) (a : J) (b : K)
    (same : ∀ v, Endpoint M a v ↔ Endpoint N b v) :
    residual M L a = residual N L b := by
  classical
  ext ⟨v,k⟩
  rw [residual_mem,residual_mem]
  have H (h : Endpoint M a v) (g : Endpoint N b v) :
      spliceIdx (fromLabelling L) (netSym (G := G)) a v h =
        spliceIdx (fromLabelling L) (netSym (G := G)) b v g := by
    exact (spliceIdx_unique (fromLabelling L) (netSym (G := G)) (netIrr (G := G)) b v g _).mp
      ((same _).mp (spliceIdx_spec (fromLabelling L) (netSym (G := G)) a v h))
  exact ⟨fun ⟨h,g⟩ => ⟨(same _).mp h, H h ((same _).mp h) ▸ g⟩,
    fun ⟨h,g⟩ => ⟨(same _).mpr h, (H ((same _).mpr h) h).symm ▸ g⟩⟩

theorem residual_pair (a : J) {u v : V} (uv : u ≠ v)
    (ends : Ends (M := M) u v a)
    (j k : Fin 3) (f : E) (he : G.ends f = {u,v})
    (hj : L.port u j = f) (hk : L.port v k = f) :
    residual M L a = pairAt u j ∪ pairAt v k := by
  classical
  have ep (x : V) : Endpoint M a x ↔ x = u ∨ x = v := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact or_comm
  have U : Endpoint M a u := (ep _).mpr (.inl rfl)
  have V' : Endpoint M a v := (ep _).mpr (.inr rfl)
  have jp : j = spliceIdx (fromLabelling L) (netSym (G := G)) a u U := by
    apply (spliceIdx_unique (fromLabelling L) (netSym (G := G)) (netIrr (G := G)) a u U _).mp
    have H := TIR3.PhysicalPortGraph.port_ends_exact L u j
    rw [hj,he] at H
    have rb : other L u j ∈ ({u,v} : Finset V) := by rw [H]; simp
    have eq := (show other L u j = u ∨ other L u j = v by simpa using rb).resolve_left
      (other_spec L u j).2
    exact (ep _).mpr (.inr eq)
  have kp : k = spliceIdx (fromLabelling L) (netSym (G := G)) a v V' := by
    apply (spliceIdx_unique (fromLabelling L) (netSym (G := G)) (netIrr (G := G)) a v V' _).mp
    have H := TIR3.PhysicalPortGraph.port_ends_exact L v k
    rw [hk,he] at H
    have rb : other L v k ∈ ({u,v} : Finset V) := by rw [H]; simp
    have eq := (show other L v k = u ∨ other L v k = v by simpa using rb).resolve_right
      (other_spec L v k).2
    exact (ep _).mpr (.inl eq)
  ext ⟨x,l⟩
  rw [residual_mem]
  by_cases hu : x = u
  · subst x
    simp [pairAt,Prod.ext_iff,uv,← jp,U]
  · by_cases hv : x = v
    · subst x
      simp [pairAt,Prod.ext_iff,uv.symm,← kp,V']
    · simp [pairAt,Prod.ext_iff,hu,hv,ep]

end TIR3.NonunitaryMasks

#print axioms TIR3.NonunitaryMasks.residual_transport
#print axioms TIR3.NonunitaryMasks.residual_pair
