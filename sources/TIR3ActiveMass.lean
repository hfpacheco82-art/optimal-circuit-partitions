import AM13Reindex

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11
namespace TIR3.ActiveMass

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}

noncomputable def active (L : Labelling G) (v : V) (e : E) (C : Finset (V × Fin 4)) : ℝ :=
  if (∑ p ∈ C, halfSig L v e p) = 1 then 1 else 0

noncomputable def mass (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (v : V) (e : E) : ℝ := ∑ i, z i * active L v e (C i)

noncomputable def relabel (L L' : Labelling G) (C : Finset (V × Fin 4)) : Finset (V × Fin 4) :=
  C.map (pointPerm L L').toEmbedding

theorem relabel_half (L L' : Labelling G) (v : V) (e : E) (C : Finset (V × Fin 4)) :
    (∑ p ∈ relabel L L' C, halfSig L' v e p) = ∑ p ∈ C, halfSig L v e p := by
  rw [relabel,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  change (if p.1 = v then signature L' (pointPerm L L' p) e else 0) = _
  rw [reindex_sig]
  rfl

theorem relabel_mass (L L' : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (v : V) (e : E) :
    mass L' (fun i => relabel L L' (C i)) z v e = mass L C z v e := by
  simp only [mass,active,relabel_half]

theorem relabel_closed (L L' : Labelling G) (C : Finset (V × Fin 4)) (e : E) :
    (∑ p ∈ relabel L L' C, signature L' p e) = ∑ p ∈ C, signature L p e := by
  rw [relabel,Finset.sum_map]
  exact Finset.sum_congr rfl (fun p _ => reindex_sig L L' p e)

theorem relabel_coverage (L L' : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (p : V × Fin 4) :
    (∑ i, z i * (if p ∈ relabel L L' (C i) then 1 else 0)) = 1 := by
  obtain ⟨q,rfl⟩ := (pointPerm L L').surjective p
  simpa only [relabel, Finset.mem_map_equiv, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hcov q

theorem endpoint_mass (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (e : E) (s t : V) (st : s ≠ t) (he : G.ends e = {s,t})
    (closed : ∀ i, ∑ p ∈ C i, signature L p e = 0) :
    mass L C z s e = mass L C z t e := by
  apply Finset.sum_congr rfl
  intro i _
  have H := closed_row L e st he (fromPointSet (C i))
  unfold halfAt at H
  rw [show toPointSet (fromPointSet (C i)) = C i from pointSetEquiv.right_inv _,closed i] at H
  have K : ∀ a b : ZMod 2, 0 = a + b → a = b := by decide
  unfold active
  rw [K _ _ H]

theorem flag_active (v : V) (e : E) (s t : V) (ell : Labels G s t e)
    (C : Finset (V × Fin 4)) (j : Fin 3) :
    (flag (maskSubset C v) j : ℝ) = active (toLabelling ell) v (ell.edge v j).val C := by
  unfold active
  rw [← flag_half_eq]
  have hb : ∀ (m : Fin 16) (j : Fin 3), flag m j ≤ 1 := by decide
  have h := hb (maskSubset C v) j
  have h' : flag (maskSubset C v) j = 0 ∨ flag (maskSubset C v) j = 1 := by omega
  rcases h' with h'|h' <;> norm_num [h']

end TIR3.ActiveMass

#print axioms TIR3.ActiveMass.relabel_mass
#print axioms TIR3.ActiveMass.endpoint_mass
#print axioms TIR3.ActiveMass.flag_active
