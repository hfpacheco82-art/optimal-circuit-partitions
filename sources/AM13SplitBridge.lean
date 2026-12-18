import AM13SplitLP
import AM13Reindex

open TIR2.V57.Geometry TIR2.V88.Separators TIR2.V80 TIR2.M08.V88 TIR2.CP07.V99.AM11
open TIR2.V87.AM13 TIR2.Amigo05.V70 M06.Bridge
open scoped BigOperators
open Classical

namespace TIR2.AM13.Tree
noncomputable section
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] {G : Network V E}
variable (N : Numbering (adj := Adjacent G))

def portEdge (v : V) (j : Fin 3) : E := (adjPort N v j).2.choose

theorem port_ends (v : V) (j : Fin 3) : G.ends (portEdge N v j) = {v, N.nbr v j} :=
  (adjPort N v j).2.choose_spec

theorem fin_pair_other {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (h : ({a,b} : Finset V) = {a,c}) : b = c := by
  have H : b ∈ ({a,c} : Finset V) := h ▸ (by simp)
  simpa [hab.symm] using H

def numberedLabelling : Labelling G where
  port v := ⟨portEdge N v, by
    intro j k h
    apply N.inject v
    exact fin_pair_other (adjPort N v j).1 (adjPort N v k).1
      ((port_ends N v j).symm.trans (h ▸ port_ends N v k))⟩
  onboard v := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp he
      exact (mem_ports G v _).mpr (by change _ ∈ G.ends (portEdge N v j); simp [port_ends])
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact (G.cubic v).le

theorem actual_port {v w : V} {e : E} (he : G.ends e = {v,w})
    {i : Fin 3} (h : N.nbr v i = w) : portEdge N v i = e :=
  G.simple ((port_ends N v i).trans (h.symm ▸ he.symm))

theorem signature_row {s t : V} {e : E}
    (r : PhysicalRow N (Enabled s t)) (he : G.ends e = {r.v,r.w}) (p : V × Fin 4) :
    signature (numberedLabelling N) p e = pointSig N p r := by
  have hn := (adjPort N r.v r.j).1
  rw [r.right] at hn
  have j := actual_port N he r.right
  have k := actual_port N (he.trans (Finset.pair_comm _ _)) r.left
  have H (v : V) (i : Fin 3) (hp : portEdge N v i = e) (u : Fin 4) :
      (if u = 3 then (1:ZMod 2)
        else if (numberedLabelling N).port v ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩ = e then 0 else 1) =
        if u.val ≠ i.val then 1 else 0 := by
    have hh (j : Fin 3) : ((numberedLabelling N).port v j = e) ↔ j = i := by
      rw [← hp]
      exact (numberedLabelling N).port v |>.injective.eq_iff
    simp_rw [hh]
    have test : ∀ u : Fin 4, ∀ i : Fin 3,
        (if u = 3 then (1 : ZMod 2) else
          if (⟨u.val % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = i then 0 else 1) =
            if u.val ≠ i.val then 1 else 0 := by decide
    exact test u i
  rcases p with ⟨v,u⟩
  by_cases hv : v = r.v
  · subst v
    simpa [signature,pointSig,he,hn] using H r.v r.j j u
  · by_cases hw : v = r.w
    · subst v
      simpa [signature,pointSig,he,hn,hn.symm] using H r.w r.k k u
    · simp [signature,pointSig,he,hv,hw]

theorem row_syndrome_equiv {s t : V} {q : E} (he : G.ends q = {s,t})
    (C : Finset (V × Fin 4)) :
    (∀ e : OpenRows q, ∑ p ∈ C, openSig (numberedLabelling N) q p e = 0) ↔
      (∀ r : PhysicalRow N (Enabled s t), ∑ p ∈ C, pointSig N p r = 0) := by
  constructor
  · intro h r
    let e := portEdge N r.v r.j
    have hends : G.ends e = {r.v,r.w} := (port_ends N r.v r.j).trans (congrArg (fun w => ({r.v,w} : Finset V)) r.right)
    have neq : e ≠ q := by
      intro hh
      have hh' : ({r.v,r.w} : Finset V) = {s,t} := hends.symm.trans (hh.symm ▸ he)
      have hv : r.v = s ∨ r.v = t := by
        have : r.v ∈ ({s,t} : Finset V) := hh' ▸ (by simp)
        simpa using this
      have hvw := (adjPort N r.v r.j).1
      rw [r.right] at hvw
      rcases hv with hv|hv
      · have : r.w ∈ ({s,t} : Finset V) := hh' ▸ (by simp)
        have hw : r.w = t := by
          have HH : r.w = s ∨ r.w = t := by simpa using this
          exact HH.resolve_left (fun H => hvw (hv.trans H.symm))
        exact r.keep (.inl ⟨hv,hw⟩)
      · have : r.w ∈ ({s,t} : Finset V) := hh' ▸ (by simp)
        have hw : r.w = s := by
          have HH : r.w = s ∨ r.w = t := by simpa using this
          exact HH.resolve_right (fun H => hvw (hv.trans H.symm))
        exact r.keep (.inr ⟨hv,hw⟩)
    have H := h ⟨e,neq⟩
    change (∑ p ∈ C, signature (numberedLabelling N) p e) = 0 at H
    simpa only [signature_row N r hends] using H
  · intro h e
    obtain ⟨v,w,hn,hh⟩ := Finset.card_eq_two.mp (G.loopless e.val)
    obtain ⟨j,hj⟩ := (N.adjNbr _ _).mp ⟨hn,e.val,hh⟩
    obtain ⟨k,hk⟩ := (N.adjNbr _ _).mp (adjacent_symm G ⟨hn,e.val,hh⟩)
    have keep : Enabled s t v w := by
      intro H
      apply e.property
      apply G.simple
      rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh.trans he.symm
      · exact hh.trans ((Finset.pair_comm _ _).trans he.symm)
    let r : PhysicalRow N (Enabled s t) := ⟨v,j,w,k,hj,hk,keep⟩
    change (∑ p ∈ C, signature (numberedLabelling N) p e.val) = 0
    simpa only [signature_row N r hh] using h r

theorem pointCircuit_equiv {s t : V} {q : E} (he : G.ends q = {s,t})
    (C : Finset (V × Fin 4)) :
    M08.V85.Circuit (openSig (numberedLabelling N) q) C ↔
      M08.V85.Circuit (pointSig N (A := Enabled s t)) C := by
  simp only [M08.V85.Circuit, row_syndrome_equiv N he]

theorem half_eq_port {s t : V} {q : E} (he : G.ends q = {s,t}) (j : Fin 3)
    (hj : N.nbr s j = t) (p : V × Fin 4) :
    halfSig (numberedLabelling N) s q p =
      if p.1 = s ∧ p.2.val ≠ j.val then 1 else 0 := by
  have hport := actual_port N he hj
  have hh (u : Fin 3) : ((numberedLabelling N).port s u = q) ↔ u = j := by
    rw [← hport]
    exact (numberedLabelling N).port s |>.injective.eq_iff
  by_cases H : p.1 = s
  · simp only [halfSig, signature, H, he, Finset.mem_insert_self, if_pos, true_and, hh]
    have T : ∀ u : Fin 4, ∀ i : Fin 3,
        (if u = 3 then (1 : ZMod 2) else
          if (⟨u.val % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = i then 0 else 1) =
            if u.val ≠ i.val then 1 else 0 := by decide
    exact T p.2 j
  · simp [halfSig,H]

#print axioms row_syndrome_equiv
#print axioms pointCircuit_equiv
#print axioms half_eq_port
end
end TIR2.AM13.Tree
