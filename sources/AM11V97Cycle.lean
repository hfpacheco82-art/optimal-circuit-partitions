import M08V88Graph
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Group.Fin.Basic

namespace TIR2.AM11.V97
open TIR2.V88.Separators
local notation "Reach" => Relation.ReflTransGen

def CycleAdj {n : ℕ} (u v : Fin (n+1)) : Prop :=
  u + 1 = v ∨ v + 1 = u

theorem cycleSymm {n : ℕ} : Symmetric (@CycleAdj n) := by
  intro u v h
  exact h.symm

theorem cycle_iff_nbr {n : ℕ} (u v : Fin (n+1)) :
    CycleAdj u v ↔ v = u + 1 ∨ v = u - 1 := by
  unfold CycleAdj
  rw [eq_comm (a := u+1), eq_sub_iff_add_eq]

theorem cycle_irrefl {n : ℕ} (h : 1 ≤ n) : Irreflexive (@CycleAdj n) := by
  intro u hu
  have h1 : (1 : Fin (n+1)) ≠ 0 := by
    intro he
    have e := congrArg Fin.val he
    have hm : 1 % (n+1) = 1 := Nat.mod_eq_of_lt (by omega)
    change 1 % (n+1) = 0 at e
    omega
  have he : u + 1 = u := hu.elim id id
  exact h1 (add_left_cancel (a := u) (he.trans (add_zero u).symm))

theorem cycle_distinct_nbr {n : ℕ} (hn : 2 ≤ n) (u : Fin (n+1)) :
    u+1 ≠ u-1 := by
  intro h
  have h' : u + 1 + 1 = u := (eq_sub_iff_add_eq.mp h)
  rw [add_assoc] at h'
  have e : (1 : Fin (n+1)) + 1 = 0 :=
    add_left_cancel (a := u) (h'.trans (add_zero u).symm)
  have hv := congrArg Fin.val e
  have hm : 1 % (n+1) = 1 := Nat.mod_eq_of_lt (by omega)
  change ((1 % (n+1)) + (1 % (n+1))) % (n+1) = 0 at hv
  rw [hm] at hv
  rw [Nat.mod_eq_of_lt (by omega : 1+1 < n+1)] at hv
  omega

theorem cycle_pos_reach_zero {n : ℕ} (u v : Fin (n+1))
    (hu : 0 < u.val) (hv : 0 < v.val) :
    Reach (Link CycleAdj (fun x => x ≠ 0)) u v := by
  have H (a b : Fin (n+1)) (h : a ≤ b) (ha : 0 < a.val) :
      Reach (Link CycleAdj (fun x => x ≠ 0)) a b := by
    let P (k : ℕ) : Prop := ∀ (c : Fin (n+1)), c.val = a.val + k →
      Reach (Link CycleAdj (fun x => x ≠ 0)) a c
    have step : ∀ k, P k := by
      intro k
      induction k with
      | zero =>
        intro c hc
        have hca : c = a := Fin.ext (by omega)
        subst c
        exact .refl
      | succ k ih =>
        intro c hc
        have hc' : a.val + k < n+1 := by have := c.isLt; omega
        let d : Fin (n+1) := ⟨a.val+k,hc'⟩
        have hi : d.val < n := by have := c.isLt; dsimp [d]; omega
        have hd : d+1 = c := by
          rw [← finRotate_succ_apply,finRotate_of_lt hi]
          exact Fin.ext (by dsimp [d]; omega)
        have hn (w : Fin (n+1)) (hw : 0 < w.val) : w ≠ 0 :=
          fun e => by simp [e] at hw
        exact (ih d rfl).tail ⟨hn d (by dsimp [d]; omega),hn c (by omega),Or.inl hd⟩
    exact step (b.val-a.val) b (by have hh : a.val ≤ b.val := h; omega)
  by_cases h : u ≤ v
  · exact H u v h hu
  · exact reach_symm _ cycleSymm (H v u (le_of_not_ge h) hv)

theorem cycle_delete {n : ℕ} (d : Fin (n+1)) :
    Conn (@CycleAdj n) (fun u => u ≠ d) := by
  intro u v hu hv
  have hp (w : Fin (n+1)) (hw : w ≠ d) : 0 < (w-d).val := by
    by_contra! h
    have H : w - d = 0 := Fin.ext (by change _ = 0; omega)
    exact hw (sub_eq_zero.mp H)
  have H := cycle_pos_reach_zero (u-d) (v-d) (hp u hu) (hp v hv)
  have mv {a b : Fin (n+1)} (hh : Reach (Link CycleAdj (fun x => x ≠ 0)) a b) :
      Reach (Link CycleAdj (fun x => x ≠ d)) (a+d) (b+d) := by
    induction hh with
    | refl => exact .refl
    | tail _ he ih =>
      have nz {x : Fin (n+1)} (hx : x ≠ 0) : x+d ≠ d :=
        fun e => hx (add_right_cancel (e.trans (zero_add d).symm))
      refine ih.tail ⟨nz he.1,nz he.2.1,?_⟩
      rcases he.2.2 with he | he
      · exact Or.inl (by rw [add_right_comm,he])
      · exact Or.inr (by rw [add_right_comm,he])
  simpa only [sub_add_cancel] using mv H

theorem cycle_conn {n : ℕ} : Conn (@CycleAdj n) (fun _ => True) := by
  intro u v _ _
  have basic (w : Fin (n+1)) : Reach (Link CycleAdj (fun _ => True)) 0 w := by
    by_cases hw : w = 0
    · subst w; exact .refl
    · have hpos : 0 < w.val := by
        by_contra! hn
        exact hw (Fin.ext (by change _ = 0; omega))
      have hN : 0 < n := by have := w.isLt; omega
      have h1 : 0 < (1 : Fin (n+1)).val := by
        change 0 < 1 % (n+1)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have rr := link_mono (@CycleAdj n) (P := fun x => x ≠ 0)
        (Q := fun _ => True) (fun _ _ => trivial) (cycle_pos_reach_zero 1 w h1 hpos)
      exact (Relation.ReflTransGen.single ⟨trivial,trivial,Or.inl (zero_add 1)⟩).trans rr
  exact (reach_symm _ cycleSymm (basic u)).trans (basic v)

#print axioms cycle_delete
#print axioms cycle_conn
end TIR2.AM11.V97
