import TIR3ActiveSTPaths
import M08V87Tight

open TIR2.V87 TIR2.V88.Separators

namespace TIR3.ZeroPriceGraph
variable {V : Type*}

def joined (B : OpenIncidences V) (m : V → Fin 16) (u v : V) : Prop :=
  (∃ i j, B.mate u i v j ∧ flag (m u) i = 1 ∧ flag (m v) j = 1) ∨
    (u = B.left ∧ v = B.right) ∨ (u = B.right ∧ v = B.left)

theorem joined_symm (B : OpenIncidences V) (m : V → Fin 16) : Symmetric (joined B m) := by
  intro u v h
  rcases h with ⟨i,j,e,hi,hj⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨j,i,B.symmetric e,hj,hi⟩
  · exact .inr (.inr ⟨b,a⟩)
  · exact .inr (.inl ⟨b,a⟩)

private theorem flags_pos : ∀ k : Fin 16, price k = 0 → k ≠ 0 →
    flag k 0 = 1 ∧ ∃ j : Fin 3, j ≠ 0 ∧ flag k j = 1 := by decide
private theorem zero_flag : ∀ j : Fin 3, flag 0 j = 0 := by decide

theorem connected_after_delete (B : OpenIncidences V) (o : BipolarData B) (m : V → Fin 16)
    (coh : coherent (B := B) m) (cost : ∀ v, price (m v) = 0)
    (left : flag (m B.left) 0 = 1) (right : flag (m B.right) 0 = 1)
    (hl : o.minorityDown B.left = true) (hr : o.minorityDown B.right = false)
    (lo : ∀ v, o.rank B.left ≤ o.rank v) (hi : ∀ v, o.rank v ≤ o.rank B.right)
    (d : V) : Conn (joined B m) (fun v => m v ≠ 0 ∧ v ≠ d) := by
  classical
  have supported {v : V} {i : Fin 3} (h : flag (m v) i = 1) : m v ≠ 0 := by
    intro e
    rw [e,zero_flag] at h
    omega
  have step (v : V) (i : Fin 3) (f : flag (m v) i = 1)
      (hport : ¬ (i = 0 ∧ (v = B.left ∨ v = B.right))) :
      ∃ (w : V) (j : Fin 3), B.mate v i w j ∧ m w ≠ 0 ∧ joined B m v w := by
    have hex : ∃ w j, B.mate v i w j := by
      by_contra h
      exact hport ((B.ports v i).mp h)
    obtain ⟨w,j,e⟩ := hex
    have hw := (coh e).symm.trans f
    exact ⟨w,j,e,supported hw,.inl ⟨i,j,e,f,hw⟩⟩
  apply TIR3.ActiveSTPaths.connected_after_delete (joined B m) (fun v => m v ≠ 0)
    o.rank (joined_symm B m) o.order B.left B.right
    (supported left) (supported right) (.inr (.inl ⟨rfl,rfl⟩)) (fun v _ => lo v)
    (fun v _ => hi v) _ _ d
  · intro v hv vl
    obtain ⟨f0,j,nj,fj⟩ := flags_pos (m v) (cost v) hv
    by_cases h : o.minorityDown v = true
    · have vr : v ≠ B.right := fun e => by rw [e,hr] at h; contradiction
      obtain ⟨w,k,hm,hW,hA⟩ := step v 0 f0 (by simp [vl,vr])
      exact ⟨w,hW,hA,(o.orientation hm).mpr (by simp [h])⟩
    · have hh : o.minorityDown v = false := Bool.eq_false_of_not_eq_true h
      obtain ⟨w,k,hm,hW,hA⟩ := step v j fj (by simp [nj])
      exact ⟨w,hW,hA,(o.orientation hm).mpr (by simp [nj,hh])⟩
  · intro v hv vr
    obtain ⟨f0,j,nj,fj⟩ := flags_pos (m v) (cost v) hv
    have go {w i k} (hm : B.mate v i w k) (h : (if i = 0 then o.minorityDown v else !(o.minorityDown v)) = false) :
        o.rank v < o.rank w := by
      apply lt_of_le_of_ne
      · apply le_of_not_gt
        intro hlt
        have E := (o.orientation hm).mp hlt
        rw [h] at E
        contradiction
      · intro e
        have same := o.order e
        subst w
        exact B.loopless hm
    by_cases h : o.minorityDown v = true
    · obtain ⟨w,k,hm,hW,hA⟩ := step v j fj (by simp [nj])
      exact ⟨w,hW,hA,go hm (by simp [nj,h])⟩
    · have vl : v ≠ B.left := fun e => h (e.symm ▸ hl)
      obtain ⟨w,k,hm,hW,hA⟩ := step v 0 f0 (by simp [vl,vr])
      exact ⟨w,hW,hA,go hm (by simpa using Bool.eq_false_of_not_eq_true h)⟩

end TIR3.ZeroPriceGraph

#print axioms TIR3.ZeroPriceGraph.connected_after_delete
