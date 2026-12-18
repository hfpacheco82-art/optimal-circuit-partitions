import TIR3IncidenceReduced
import TIR3LocalAllowed

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced
open TIR2.V88.Separators TIR2.V80

namespace TIR3.OpeningTransport

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}

theorem close_column (L : Labelling G) (q : E) (s t : V) (st : s ≠ t)
    (he : G.ends q = {s,t}) (C : Finset (V × Fin 4))
    (hopen : ∀ f, ∑ p ∈ C, openSig L q p f = 0)
    (hbal : (∑ p ∈ C, halfSig L s q p) = ∑ p ∈ C, halfSig L t q p) :
    ∀ f, ∑ p ∈ C, signature L p f = 0 := by
  intro f
  by_cases hf : f = q
  · subst f
    have H := closed_row L q st he (fromPointSet C)
    unfold halfAt at H
    rw [show toPointSet (fromPointSet C) = C from pointSetEquiv.right_inv _] at H
    have Z : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [H,hbal,Z]
  · exact hopen ⟨f,hf⟩

/-- For an arbitrary physically tight edge, use an auxiliary bipolar number-
ing at that edge. This starts with the incidence-row model, not the full
odd-row system, and never requires a circuit to stay minimal on reopening. -/
theorem arbitrary_tight_edge (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q e : E) (l r s t : V) (lr : l ≠ r) (st : s ≠ t)
    (hq : G.ends q = {l,r}) (he : G.ends e = {s,t}) (bc : Biconn (Adjacent G))
    (hne : ∀ i, (C i).Nonempty)
    (hopen : ∀ i f, ∑ p ∈ C i, openSig L q p f = 0)
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L l q p) = ∑ p ∈ C i, halfSig L r q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s e = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1) :
    ∃ (ell : Labels G s t e) (o : BipolarData (incidence ell st he)),
      o.minorityDown s = true ∧ o.minorityDown t = false ∧
      (∀ v, mass L C z v (ell.edge v 0).val = 1) ∧
      (∀ i, 0 < z i → TIR3.LocalMassBridge.allowed (maskSubset (relabel L (toLabelling ell) (C i)) s)) := by
  classical
  have closed (i : I) := close_column L q l r lr hq (C i) (hopen i) (hbal i)
  obtain ⟨ell,o,hl,hr,_⟩ := exists_bipolar_open_full st he bc
  obtain ⟨tight,cost⟩ := TIR3.PhysicalTightness.transport_physical L C z e s t st he ell o hl hr
    hne closed hz hcov ((reduced_incidence_iff L C z).mp hodd) htight opt
  refine ⟨ell,o,hl,hr,tight,fun i hi => ?_⟩
  let L' := toLabelling ell
  let D := relabel L L' (C i)
  let m := maskSubset D
  have coh : coherent (B := incidence ell st he) m :=
    coherent_mask_of_open ell st he D (fun f => (relabel_closed L L' (C i) f.val).trans (closed i f.val))
  have bal : flag (m s) 0 = flag (m t) 0 := by
    have A := flag_half_eq ell D s 0
    have B := flag_half_eq ell D t 0
    rw [ell.port_left,relabel_half] at A
    rw [ell.port_right,relabel_half] at B
    have F := closed_row L e st he (fromPointSet (C i))
    unfold halfAt at F
    rw [show toPointSet (fromPointSet (C i)) = C i from pointSetEquiv.right_inv _,closed i e,← A,← B] at F
    have hbit : ∀ (x y : Fin 16), (0 : ZMod 2) = (flag x 0 : ZMod 2) + (flag y 0 : ZMod 2) →
        flag x 0 = flag y 0 := by decide
    exact hbit _ _ F
  have act : (flag (m s) 0 : ℝ) = active L s e (C i) := by
    rw [flag_active s e s t ell,ell.port_left]
    exact if_congr (Iff.of_eq (congrArg (· = (1 : ZMod 2)) (relabel_half L L' s e (C i)))) rfl rfl
  have rc : (∑ v, (price (m v) : ℝ)) + 4 * (flag (m s) 0 : ℝ) = 4 := by
    have H := cost i hi
    change (∑ v, (price (m v) : ℝ)) = _ at H
    rw [H,act]
    ring
  exact TIR3.LocalAllowed.allowed_at_tight_port o hl m coh bal (by exact_mod_cast rc)

end TIR3.OpeningTransport

#print axioms TIR3.OpeningTransport.arbitrary_tight_edge
