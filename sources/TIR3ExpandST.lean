import TIR3GeneralST
import TIR3ContractBiconn
import M08V87STOrder

namespace TIR3.ExpandST
open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators TIR3.ContractBiconn
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E}

theorem expand {a v b : V} (av : Adjacent G a v) (ab : Adjacent G a b)
    (vb : v ≠ b) (bc : Biconn (Adjacent G)) (nonSep : Conn (Adjacent G) (DeleteTwo a v))
    (other : ∃ w, w ≠ a ∧ w ≠ v ∧ Adjacent G v w) :
    ∃ f, TIR2.V87.STOrder.STPartial G Finset.univ f a b ∧
      ∀ w, w ≠ a → w ≠ v → f v < f w := by
  classical
  let pr := project av.1
  let R := quotientAdj (Adjacent G) av.1
  let sa : Contracted v := ⟨a,av.1⟩
  let tb : Contracted v := ⟨b,vb.symm⟩
  have stb : R sa tb := ⟨fun h => ab.1 (congrArg Subtype.val h),
    a,b,project_a av.1,project_of_ne av.1 vb.symm,ab⟩
  obtain ⟨g,mode⟩ := TIR3.GeneralST.exists_st_order R
    (quotient_symm _ _ (fun _ _ h => adjacent_symm G h)) (quotient_irr _ _)
    (quotient_biconn _ _ bc nonSep) stb
  let f (w : V) := if w = a then 0 else if w = v then 1 else g (pr w) + 2
  have fa : f a = 0 := by simp [f]
  have fv : f v = 1 := by simp [f,av.1.symm]
  have fgen (w : V) (wa : w ≠ a) (wv : w ≠ v) : f w = g (pr w) + 2 := by simp [f,wa,wv]
  have pre (w : V) (wa : w ≠ a) (wv : w ≠ v) : f v < f w := by rw [fv,fgen w wa wv]; omega
  have pr_regular {w x : V} (wa : w ≠ a) (wv : w ≠ v) (h : pr x = pr w) : x = w := by
    by_cases xv : x = v
    · subst x
      rw [show pr v = sa from project_removed av.1,show pr w = ⟨w,wv⟩ from project_of_ne av.1 wv] at h
      exact (wa (congrArg Subtype.val h).symm).elim
    · exact congrArg Subtype.val ((project_of_ne av.1 xv).symm.trans (h.trans (project_of_ne av.1 wv)))
  have lift_lt {x y : V} (h : g (pr x) < g (pr y)) : f x < f y := by
    have common {z : V} (hz : z = a ∨ z = v) : pr z = sa := by
      rcases hz with rfl|rfl
      · exact project_a av.1
      · exact project_removed av.1
    have ya : y ≠ a := by
      intro eq
      have hh := mode.first (pr x) (Finset.mem_univ _) (fun H => by rw [H,common (.inl eq)] at h; omega)
      rw [common (.inl eq)] at h
      omega
    have yv : y ≠ v := by
      intro eq
      have hh := mode.first (pr x) (Finset.mem_univ _) (fun H => by rw [H,common (.inr eq)] at h; omega)
      rw [common (.inr eq)] at h
      omega
    by_cases xa : x = a
    · rw [xa,fa,fgen _ ya yv]; omega
    by_cases xv : x = v
    · rw [xv,fv,fgen _ ya yv]; omega
    · rw [fgen _ xa xv,fgen _ ya yv]; omega
  have inj : Function.Injective f := by
    intro x y he
    by_cases xa : x = a
    · subst x
      by_cases ya : y = a
      · exact ya.symm
      by_cases yv : y = v
      · rw [fa,yv,fv] at he; omega
      · rw [fa,fgen _ ya yv] at he; omega
    by_cases xv : x = v
    · subst x
      by_cases ya : y = a
      · rw [fv,ya,fa] at he; omega
      by_cases yv : y = v
      · exact yv.symm
      · rw [fv,fgen _ ya yv] at he; omega
    by_cases ya : y = a
    · rw [ya,fa,fgen _ xa xv] at he; omega
    by_cases yv : y = v
    · rw [yv,fv,fgen _ xa xv] at he; omega
    · rw [fgen _ xa xv,fgen _ ya yv] at he
      exact pr_regular ya yv (mode.inj _ (Finset.mem_univ _) _ (Finset.mem_univ _) (by omega))
  refine ⟨f,⟨Finset.mem_univ _,Finset.mem_univ _,ab.1,fun x _ y _ h => inj h,?_,?_,?_,?_⟩,pre⟩
  · intro w _ wa
    by_cases wv : w = v
    · rw [wv,fa,fv]; decide
    · rw [fa,fgen _ wa wv]; omega
  · intro w _ wb
    by_cases wa : w = a
    · rw [wa,fa,fgen _ ab.1.symm vb.symm]; omega
    by_cases wv : w = v
    · rw [wv,fv,fgen _ ab.1.symm vb.symm]; omega
    · have h := mode.last (pr w) (Finset.mem_univ _) (fun eq =>
        wb (pr_regular ab.1.symm vb.symm (eq.trans (project_of_ne av.1 vb.symm).symm)))
      apply lift_lt
      exact (congrArg g (project_of_ne av.1 vb.symm)).symm ▸ h
  · intro w _ wa
    by_cases wv : w = v
    · exact ⟨a,Finset.mem_univ _,wv.symm ▸ av,by rw [wv,fa,fv]; decide⟩
    · have ne : pr w ≠ sa := fun h => wa (congrArg Subtype.val
        ((project_of_ne av.1 wv).symm.trans h))
      obtain ⟨c,_,hc,hh⟩ := mode.preceding _ (Finset.mem_univ _) ne
      obtain ⟨x,y,hx,hy,hxy⟩ := hc.2
      have eq := pr_regular wa wv hy
      exact ⟨x,Finset.mem_univ _,eq ▸ hxy,lift_lt (x := x) (y := w) (by change g (project av.1 x) < g (project av.1 w); rw [hx]; exact hh)⟩
  · intro w _ wb
    by_cases wa : w = a
    · exact ⟨v,Finset.mem_univ _,wa.symm ▸ av,by rw [wa,fa,fv]; decide⟩
    by_cases wv : w = v
    · obtain ⟨x,xa,xv,hx⟩ := other
      exact ⟨x,Finset.mem_univ _,wv.symm ▸ hx,wv.symm ▸ pre x xa xv⟩
    · have ne : pr w ≠ tb := fun eq =>
        wb (pr_regular ab.1.symm vb.symm (eq.trans (project_of_ne av.1 vb.symm).symm))
      obtain ⟨c,_,hc,hh⟩ := mode.following _ (Finset.mem_univ _) ne
      obtain ⟨x,y,hx,hy,hxy⟩ := hc.2
      have eq := pr_regular wa wv hx
      exact ⟨y,Finset.mem_univ _,eq ▸ hxy,lift_lt (x := w) (y := y) (by change g (project av.1 w) < g (project av.1 y); rw [hy]; exact hh)⟩

end TIR3.ExpandST

#print axioms TIR3.ExpandST.expand
