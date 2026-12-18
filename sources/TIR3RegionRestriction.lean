import TIR3RegionIdentify
import TIR3NumberingRoundtrip
import AM11V98Restricted

open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip TIR3.PhysicalPortGraph
open TIR3.RegionConnectivity TIR3.RegionReadout TIR3.RegionIdentify

namespace TIR3.RegionRestriction
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false

/-- Two incident restricted copies of a cell always extend to incident
full copies: on a discarded coordinate use the fixed value of an exterior
endpoint if it exists. -/
theorem lift_restricted_edge (P : J → Prop)
    (x y : Copy (restrictLabels M S P)) (h : core (restrictLabels M S P) x y) :
    ∃ a b : Copy S, a.orig = x.orig ∧ b.orig = y.orig ∧ a.bits = b.bits ∧
      (∀ j : {i // P i}, a.bits j = x.bits j) := by
  classical
  let k (i : J) := if hp : P i then x.bits ⟨i,hp⟩
    else if Endpoint M i x.orig then S.side i y.orig else S.side i x.orig
  let a := copyAt S x.orig k (by
    intro i hi
    by_cases hp : P i
    · simpa [k,hp] using x.fixed ⟨i,hp⟩ hi
    · simp [k,hp,hi])
  let b := copyAt S y.orig k (by
    intro i hi
    by_cases hp : P i
    · simpa [k,hp,congrFun h.2 ⟨i,hp⟩] using y.fixed ⟨i,hp⟩ hi
    · by_cases ht : Endpoint M i x.orig
      · simp [k,hp,ht]
      · simpa [k,hp,ht] using S.same i x.orig y.orig ht hi h.1)
  exact ⟨a,b,rfl,rfl,rfl,fun j => by simp [a,copyAt,k,j.property]⟩

def fibreRegion (P : J → Prop) (b : {i // P i} → Bool) (c : Cells S) : Prop :=
  ∀ i : {i // P i}, c.val i = b i

theorem flag_restriction (P : J → Prop) (b : {i // P i} → Bool) (u : V) (j : Fin 3) :
    regionFlag M S L (fibreRegion M S P b) u j ↔
      flagAt (pieceMask (fromLabelling L) (restrictLabels M S P) b u) j = true := by
  rw [pieceMask_flag]
  constructor
  · rintro ⟨x,y,hx,uv,he,eq,R⟩
    have H : y.orig = other L u j := by
      have hy : y.orig ∈ G.ends (L.port u j) := by rw [he]; simp
      rw [port_ends_exact L u j] at hy
      have hh : y.orig = u ∨ y.orig = other L u j := by simpa using hy
      exact hh.resolve_left uv.symm
    refine ⟨projectCopy M S P x,projectCopy M S P y,hx,H,funext R,?_⟩
    exact funext (fun i => (congrFun eq i).symm.trans (R i))
  · rintro ⟨x,y,hx,hy,bx,by'⟩
    have xy : core (restrictLabels M S P) x y :=
      ⟨by rw [hx,hy]; exact adjPort (fromLabelling L) u j,bx.trans by'.symm⟩
    obtain ⟨a,c,ha,hc,eq,hb⟩ := lift_restricted_edge M S P x y xy
    have H : c.orig = other L u j := hc.trans hy
    refine ⟨a,c,ha.trans hx,?_ ,?_ ,eq,?_⟩
    · rw [H]; exact (other_spec L u j).2.symm
    · rw [H]; exact port_ends_exact L u j
    · exact fun i => (hb i).trans (congrFun bx i)

theorem mask_restriction (P : J → Prop) (b : {i // P i} → Bool) :
    regionMask M S L (fibreRegion M S P b) = pieceMask (fromLabelling L) (restrictLabels M S P) b := by
  classical
  funext u
  by_cases H : ∃ x : Copy (restrictLabels M S P), x.orig = u ∧ x.bits = b
  · obtain ⟨x,rfl,hx⟩ := H
    have same (j : Fin 3) : decide (regionFlag M S L (fibreRegion M S P b) x.orig j) =
        decide (colAt (fromLabelling L) x j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [flag_restriction]
      have h := pieceMask_present (fromLabelling L) b x hx
      rw [h]
      fin_cases j <;> simp [flagAt,buildFlags]
    rw [regionMask,same 0,same 1,same 2,pieceMask_present (fromLabelling L) b x hx]
  · have eq := pieceMask_absent (fromLabelling L) b u H
    have F (j : Fin 3) : ¬ regionFlag M S L (fibreRegion M S P b) u j := by
      rw [flag_restriction,eq]
      fin_cases j <;> decide
    simp [regionMask,F,eq,buildMask]

end TIR3.RegionRestriction

#print axioms TIR3.RegionRestriction.mask_restriction
