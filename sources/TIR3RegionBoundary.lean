import TIR3RegionRestriction

open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree
open TIR3.RegionConnectivity TIR3.RegionRestriction

namespace TIR3.RegionBoundary
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

def boundary (R : Cells S → Prop) (i : J) : Prop :=
  ∃ c d : Cells S, quotientAdj S i c.val d.val ∧ ¬ (R c ↔ R d)

theorem proj_fibre_unchanged (R : Cells S → Prop) (a b : Copy S)
    (proj : projectCopy M S (boundary M S R) a = projectCopy M S (boundary M S R) b) :
    R (cell M S a) ↔ R (cell M S b) := by
  classical
  have src : a.orig = b.orig := congrArg (fun x : Copy (restrictLabels M S (boundary M S R)) => x.orig) proj
  by_cases eq : a.bits = b.bits
  · rw [show cell M S a = cell M S b from Subtype.ext eq]
  · have ne : ∃ i, a.bits i ≠ b.bits i := by
      apply Classical.byContradiction
      intro N
      apply eq
      funext i
      exact Classical.byContradiction (fun h => N ⟨i,h⟩)
    obtain ⟨i,hi⟩ := ne
    have H : Endpoint M i a.orig := by
      apply Classical.byContradiction
      intro N
      have N' : ¬ Endpoint M i b.orig := src ▸ N
      exact hi (by rw [a.fixed i N,b.fixed i N',src])
    obtain ⟨x,hx,xbit⟩ := TIR3.RegionConnectivity.left_copy M S a H
    obtain ⟨y,hy,ybit⟩ := TIR3.RegionConnectivity.left_copy M S b (src ▸ H)
    apply Classical.byContradiction
    intro N
    have auxh : aux S i x y :=
      ⟨hx,hy,fun h => hi ((congrFun xbit i).symm.trans (h.trans (congrFun ybit i)))⟩
    have pb : boundary M S R i := ⟨cell M S a,cell M S b,⟨x,y,xbit,ybit,auxh⟩,N⟩
    exact hi (congrArg (fun c : Copy (restrictLabels M S (boundary M S R)) => c.bits ⟨i,pb⟩) proj)

theorem region_boundary_fibre (R : Cells S → Prop)
    (connected : Conn (cellGraph S).Adj R)
    (cub : Cubic (Adjacent G)) (bc : Biconn (Adjacent G)) {s t : V} (hs : Adjacent G s t)
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (c₀ : Cells S) (h₀ : R c₀) :
    R = fibreRegion M S (boundary M S R) (fun j => c₀.val j) := by
  classical
  let P := boundary M S R
  funext c
  apply propext
  constructor
  · intro hc j
    have path := connected c c₀ hc h₀
    apply reach_closed (cellGraph S).Adj path (Q := fun d : Cells S => c.val j = d.val j) rfl
    rintro a b ⟨ha,hb,i,u,v,hu,hv,auxh⟩ eq
    have ij : j.val ≠ i := by
      intro h
      have J : boundary M S R i := h ▸ j.property
      obtain ⟨d,e,DE,Diff⟩ := J
      have AB : quotientAdj S i a.val b.val := ⟨u,v,hu,hv,auxh⟩
      rcases (quotient_one_edge_per_index S i).2 _ _ AB with ab|ab <;>
        rcases (quotient_one_edge_per_index S i).2 _ _ DE with de|de
      all_goals
        have Hd : R d := by
          first
          | exact (show a = d from Subtype.ext (ab.1.trans de.1.symm)) ▸ ha
          | exact (show b = d from Subtype.ext (ab.2.trans de.1.symm)) ▸ hb
        have He : R e := by
          first
          | exact (show a = e from Subtype.ext (ab.1.trans de.2.symm)) ▸ ha
          | exact (show b = e from Subtype.ext (ab.2.trans de.2.symm)) ▸ hb
        exact Diff (iff_of_true Hd He)
    exact eq.trans ((congrFun hu j).symm.trans ((aux_other_bits S ij auxh).trans (congrFun hv j)))
  · intro hc
    obtain ⟨a,_,ab⟩ := Finset.mem_image.mp c₀.property
    obtain ⟨b,_,bb⟩ := Finset.mem_image.mp c.property
    have ha : R (cell M S a) := (show cell M S a = c₀ from Subtype.ext ab).symm ▸ h₀
    have eq : (projectCopy M S P a).bits = (projectCopy M S P b).bits := by
      funext j
      exact (congrFun ab j).trans ((hc j).symm.trans ((congrFun bb j).symm))
    have Seq := (opened_cell_iff (restrictLabels M S P) (netSym (G := G)) (netIrr (G := G))
      cub bc hs (fun j h => ho j h) _ _).mpr eq
    have propagate {x y : Copy (restrictLabels M S P)}
        (p : Relation.ReflTransGen (boundedCore (restrictLabels M S P) (Enabled s t)) x y) :
        ∀ a b : Copy S, projectCopy M S P a = x → projectCopy M S P b = y →
          (R (cell M S a) ↔ R (cell M S b)) := by
      induction p with
      | refl =>
        intro a b ha hb
        exact proj_fibre_unchanged M S R a b (ha.trans hb.symm)
      | @tail b₁ c₁ _ h ih =>
        intro a b ha hb
        obtain ⟨p,q,hp,hq,eq,hbit⟩ := lift_restricted_edge M S P _ _ h.1
        have pu : projectCopy M S P p = b₁ := Copy.ext' _ hp (funext hbit)
        have qv : projectCopy M S P q = c₁ := by
          apply Copy.ext' _ hq
          funext j
          exact (congrFun eq j).symm.trans ((hbit j).trans (congrFun h.1.2 j))
        have cells : cell M S p = cell M S q := Subtype.ext eq
        exact (ih a p ha pu).trans ((Iff.of_eq (congrArg R cells)).trans
          (proj_fibre_unchanged M S R q b (qv.trans hb.symm)))
    exact (show cell M S b = c from Subtype.ext bb) ▸ ((propagate Seq a b rfl rfl).mp ha)

end TIR3.RegionBoundary

#print axioms TIR3.RegionBoundary.region_boundary_fibre
