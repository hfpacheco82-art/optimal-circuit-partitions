import TIR3NumberingRoundtrip
import TIR3RepeatedPairColour

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph TIR3.TricolourGraph TIR3.PhysicalPalettePaths
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.PairPortLocal TIR3.RepeatedPairColour TIR3.NumberingRoundtrip

namespace TIR3.ExactResidual
set_option linter.unusedSectionVars false

variable {V E C I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))
local notation "F" => J L q S d cv
local notation "N" => fromLabelling L
variable (M : SplitSpec (I := I) (Adjacent G))

private theorem sub_dlocal :
    ∀ (i : Fin 3) (a : Mask), selected a 3 = true → selected a i.castSucc = true →
      subMask (dlocal i) a := by decide
private theorem dlocal_ne_zero : ∀ i : Fin 3, dlocal i ≠ zeroMask := by decide

theorem residual_coherent (i : I) :
    coherent L (DMask (M := M) N (TIR2.AM13.Tree.netSym (G := G)) i) := by
  intro e u hu v hv
  by_cases huv : u = v
  · subst v; rfl
  · obtain ⟨j,hj⟩ := port_onto L u e ((mem_ports G u _).mpr hu)
    obtain ⟨k,hk⟩ := port_onto L v e ((mem_ports G v _).mpr hv)
    have hEnds := endpoints_eq huv hu hv
    have H₁ : other L u j = v :=
      TIR2.AM13.Tree.fin_pair_other (other_spec L u j).2.symm huv ((port_ends_exact L u j).symm.trans (hj.symm ▸ hEnds))
    have H₂ : other L v k = u :=
      TIR2.AM13.Tree.fin_pair_other (other_spec L v k).2.symm (Ne.symm huv)
        ((port_ends_exact L v k).symm.trans (hk.symm ▸ hEnds.trans (pair_comm _ _)))
    let sym := TIR2.AM13.Tree.netSym (G := G)
    let irr := TIR2.AM13.Tree.netIrr (G := G)
    have J₁ := DMask_flag (M := M) N sym irr i u j
    have J₂ := DMask_flag (M := M) N sym irr i v k
    change _ ↔ Endpoint M i u ∧ Endpoint M i (other L u j) at J₁
    change _ ↔ Endpoint M i v ∧ Endpoint M i (other L v k) at J₂
    rw [H₁] at J₁
    rw [H₂] at J₂
    exact (hj ▸ mem_localActive_flag L _ u j).trans
      (J₁.trans (and_comm.trans (J₂.symm.trans (hk ▸ mem_localActive_flag L _ v k).symm)))

theorem owns_local (v : {x : V // x ∈ S}) (c : C) (k : Fin 4)
    (h : colour S d cv v k = c) : selected (reconstruct S (d c) v.val) k = true := by
  have H := (TIR3.PhysicalColours.owner_spec S d cv (.inl (v,k)) c).mpr h
  change selected ((d c).1 v) k = true at H
  simpa [reconstruct,v.property] using H

include hc in
/-- The repeated colour gives exactly the historical residual mask, not
just the inclusion of its four points in a larger circuit. -/
theorem repeated_is_residual [DecidableRel (F).Adj]
    (bc : Biconn (Adjacent G))
    (ho : ∀ (v : {x : V // x ∈ S}) (i : Fin 3),
      L.port v.val i = q → (active (colour S d cv v) i).card ≤ 1)
    (i : I) (e : (F).Adj (M.left i) (M.right i))
    (pair : ∀ x : {x : V // x ∈ S},
      componentOf L q S d cv x = componentOf L q S d cv
        ⟨M.left i,(J_adj_selected L q S d cv e).1⟩ → x.val = M.left i ∨ x.val = M.right i)
    (tree : (incidence (row (componentOf L q S d cv)
      (fun x => totalPal S d cv x.val))).IsTree) :
    let u : {x : V // x ∈ S} := ⟨M.left i,(J_adj_selected L q S d cv e).1⟩
    reconstruct S (d (colour S d cv u 3)) = DMask (M := M) N (TIR2.AM13.Tree.netSym (G := G)) i := by
  classical
  intro u
  let v : {x : V // x ∈ S} := ⟨M.right i,(J_adj_selected L q S d cv e).2⟩
  let sym := TIR2.AM13.Tree.netSym (G := G)
  let irr := TIR2.AM13.Tree.netIrr (G := G)
  let c := colour S d cv u 3
  have ep : (F).Adj u.val v.val := e
  have pair' (x : {x : V // x ∈ S}) (h : componentOf L q S d cv x = componentOf L q S d cv u) :
      x = u ∨ x = v := (pair x h).imp Subtype.ext Subtype.ext
  obtain ⟨du,dv⟩ := degree_of_pair L q S d cv ep pair'
  have r := repeated_colour_agrees L q S d cv hc bc ho ep pair' tree
  obtain ⟨j,hj,hjv⟩ := (physical_neighbor_iff L (keep L q S d cv) u.val v.val).mp ep
  obtain ⟨k,hk,hku⟩ := (physical_neighbor_iff L (keep L q S d cv) v.val u.val).mp ep.symm
  have lu := degree_one_repeated_colour L q S d cv hc ho u j du hj
  have lv := degree_one_repeated_colour L q S d cv hc ho v k dv hk
  let D := DMask (M := M) N sym i
  have el : Endpoint M i u.val := Or.inl rfl
  have er : Endpoint M i v.val := Or.inr rfl
  have jl : j = spliceIdx N sym i u.val el :=
    (spliceIdx_unique N sym irr i u.val el j).mp (by change Endpoint M i (other L u.val j); rwa [hjv])
  have kr : k = spliceIdx N sym i v.val er :=
    (spliceIdx_unique N sym irr i v.val er k).mp (by change Endpoint M i (other L v.val k); rwa [hku])
  have Dl : D u.val = dlocal j := (DMask_here N sym i u.val el).trans (congrArg dlocal jl.symm)
  have Dr : D v.val = dlocal k := (DMask_here N sym i v.val er).trans (congrArg dlocal kr.symm)
  have sub (x : V) : subMask (D x) (reconstruct S (d c) x) := by
    by_cases h : Endpoint M i x
    · rcases h with h|h
      · change x = u.val at h
        rw [h,Dl]
        exact sub_dlocal j _ (owns_local S d cv u c 3 rfl) (owns_local S d cv u c _ lu.1.symm)
      · change x = v.val at h
        rw [h,Dr]
        exact sub_dlocal k _ (owns_local S d cv v c 3 r.symm)
          (owns_local S d cv v c _ (lv.1.symm.trans r.symm))
    · rw [show D x = zeroMask from DMask_off N sym i x h]
      exact zeroMask_sub _
  exact (((literalCircuit_iff_minimal L _).mp (hc c)).2.2 D sub
    (residual_coherent L M i) ⟨u.val, Dl ▸ dlocal_ne_zero j⟩).symm

end TIR3.ExactResidual

#print axioms TIR3.ExactResidual.repeated_is_residual
