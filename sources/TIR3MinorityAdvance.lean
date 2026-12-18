import TIR3ExpandST
import AM13SelectedFamily
import M08V87BipolarLabels

namespace TIR3.MinorityAdvance
open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators TIR2.V87
open TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.AM13.Tree
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E}

theorem unique_lower_port {a b v : V} {q e : E} (ab : a ≠ b)
    (hq : G.ends q = {a,b}) (av : Adjacent G a v) (vb : v ≠ b)
    (he : G.ends e = {a,v}) (ell : Labels G a b q)
    (o : BipolarData (incidence ell ab hq))
    (lower : o.rank a < o.rank v)
    (others : ∀ w, w ≠ a → w ≠ v → o.rank v < o.rank w) :
    (ell.edge v 0).val = e := by
  classical
  have enq : e ≠ q := by
    intro eq
    have H : v ∈ G.ends q := eq ▸ (by simp [he] : v ∈ G.ends e)
    rw [hq] at H
    exact (Finset.mem_insert.mp H).elim av.1.symm (fun hv => vb (Finset.mem_singleton.mp hv))
  let j := (ell.edge v).symm ⟨e,(mem_ports G v e).mpr (by simp [he])⟩
  let k := (ell.edge a).symm ⟨e,(mem_ports G a e).mpr (by simp [he])⟩
  have hj : (ell.edge v j).val = e := congrArg Subtype.val ((ell.edge v).apply_symm_apply _)
  have hk : (ell.edge a k).val = e := congrArg Subtype.val ((ell.edge a).apply_symm_apply _)
  have mate : (incidence ell ab hq).mate v j a k :=
    ⟨av.1.symm,hj.trans hk.symm,fun h => enq (hj ▸ h)⟩
  have j0 : j = 0 := by
    by_contra n0
    have mD : (!(o.minorityDown v)) = true := by simpa [n0] using (o.orientation mate).mp lower
    have hh : ∀ j : Fin 3, j ≠ 0 → ∃ l : Fin 3, l ≠ 0 ∧ l ≠ j := by decide
    have otherHigh := hh j n0
    obtain ⟨l,l0,lj⟩ := otherHigh
    obtain ⟨w,i,mw⟩ := (incidence ell ab hq).high_has_mate v l l0
    have lt := (o.orientation mw).mpr (by simpa [l0] using mD)
    have wa : w = a := by
      by_cases hwa : w = a
      · exact hwa
      · exact ((not_lt_of_ge (others w hwa mw.1.symm).le) lt).elim
    subst w
    exact lj ((incidence ell ab hq).simple mw mate).1
  simpa only [j0] using hj

theorem minority_numbering {a b v : V} {q e : E} (ab : a ≠ b) (hq : G.ends q = {a,b})
    (av : Adjacent G a v) (vb : v ≠ b) (he : G.ends e = {a,v})
    (bc : Biconn (Adjacent G)) (nonSep : Conn (Adjacent G) (DeleteTwo a v)) :
    ∃ (ell : Labels G a b q) (o : BipolarData (incidence ell ab hq)),
      o.minorityDown a = true ∧ o.minorityDown b = false ∧ (ell.edge v 0).val = e := by
  classical
  have other : ∃ w, w ≠ a ∧ w ≠ v ∧ Adjacent G v w := by
    obtain ⟨N⟩ := (show Nonempty (Numbering (adj := Adjacent G)) from
      ⟨TIR2.V87.NetworkOpening.numbering (Classical.choose (exists_bipolar_open_full ab hq bc))⟩)
    obtain ⟨x,y,z,xy,xz,yz,H⟩ := cubic_numbering N v
    have ax : Adjacent G v x := (H x).mpr (.inl rfl)
    have ay : Adjacent G v y := (H y).mpr (.inr (.inl rfl))
    by_cases xa : x = a
    · exact ⟨y,fun h => xy (xa.trans h.symm),ay.1.symm,ay⟩
    · exact ⟨x,xa,ax.1.symm,ax⟩
  obtain ⟨f,st,seconds⟩ := TIR3.ExpandST.expand av ⟨ab,q,hq⟩ vb bc nonSep other
  obtain ⟨ell,o,hr,hl,hright⟩ := exists_labels_of_st_full G ab hq st
  refine ⟨ell,o,hl,hright,unique_lower_port ab hq av vb he ell o ?_ ?_⟩
  · rw [hr]
    exact st.first v (Finset.mem_univ _) av.1.symm
  · rw [hr]
    exact seconds

end TIR3.MinorityAdvance

#print axioms TIR3.MinorityAdvance.minority_numbering
