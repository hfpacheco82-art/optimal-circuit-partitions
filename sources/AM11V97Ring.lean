import AM11V97Cycle
namespace TIR2.AM11.V97
open TIR2.V88.Separators

noncomputable section
set_option linter.unusedSectionVars false
variable {A : Type*} [Fintype A]

def ringIndex (hd : 2 ≤ Fintype.card A) : A × Bool ≃ Fin ((2 * Fintype.card A - 1) + 1) := by
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  exact (Equiv.prodCongr e finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (by omega)))

def RingAdj (hd : 2 ≤ Fintype.card A) (u v : A × Bool) : Prop :=
  CycleAdj (ringIndex hd u) (ringIndex hd v)

theorem ring_symm (hd : 2 ≤ Fintype.card A) : Symmetric (RingAdj hd) :=
  fun _ _ h => cycleSymm h

theorem ring_irrefl (hd : 2 ≤ Fintype.card A) : Irreflexive (RingAdj hd) :=
  fun u h => cycle_irrefl (by omega : 1 ≤ 2*Fintype.card A-1) (ringIndex hd u) h

theorem reach_map {X Y : Type*} (f : X → Y) {R : X → X → Prop} {S : Y → Y → Prop}
    (hmap : ∀ x y, R x y → S (f x) (f y)) {u v : X} (h : Relation.ReflTransGen R u v) :
    Relation.ReflTransGen S (f u) (f v) := by
  induction h with
  | refl => exact .refl
  | tail _ q ih => exact ih.tail (hmap _ _ q)

theorem ring_survivor (hd : 2 ≤ Fintype.card A) (d : A × Bool) :
    Conn (RingAdj hd) (fun u => u ≠ d) := by
  intro u v hu hv
  let e := ringIndex hd
  have H := cycle_delete (e d) (e u) (e v)
    (fun h => hu (e.injective h)) (fun h => hv (e.injective h))
  have hh := reach_map e.symm (R := Link CycleAdj (fun z => z ≠ e d))
    (S := Link (RingAdj hd) (fun z => z ≠ d)) (by
      intro x y he
      have neq (z : Fin ((2 * Fintype.card A - 1) + 1)) (h : z ≠ e d) :
          e.symm z ≠ d := by
        intro h'
        apply h
        rw [← h', e.apply_symm_apply]
      exact ⟨neq _ he.1,neq _ he.2.1,by simpa [RingAdj,e] using he.2.2⟩) H
  simpa only [e.symm_apply_apply] using hh

theorem ring_conn (hd : 2 ≤ Fintype.card A) : Conn (RingAdj hd) (fun _ => True) := by
  intro u v _ _
  let e := ringIndex hd
  have hh := reach_map e.symm (R := Link CycleAdj (fun _ => True))
    (S := Link (RingAdj hd) (fun _ => True)) (by
      intro x y he
      exact ⟨trivial,trivial,by simpa [RingAdj,e] using he.2.2⟩)
    (cycle_conn (e u) (e v) trivial trivial)
  simpa only [e.symm_apply_apply] using hh

theorem ringIndex_pair (hd : 2 ≤ Fintype.card A) (a : A) (b : Bool) :
    (ringIndex hd (a,b)).val = 2 * (Fintype.equivFin A a).val + b.toNat := by
  cases b <;> simp [ringIndex,finTwoEquiv, Nat.add_comm]

theorem ring_seam (hd : 2 ≤ Fintype.card A) (a : A) :
    RingAdj hd (a,false) (a,true) := by
  left
  apply Fin.ext
  have h := (Fintype.equivFin A a).isLt
  have H : 1 < (2*Fintype.card A - 1 + 1) := by omega
  have hp : (ringIndex hd (a,false)).val + 1 < (2*Fintype.card A - 1 + 1) := by
    rw [ringIndex_pair]
    simp
    omega
  rw [← finRotate_succ_apply,coe_finRotate_of_ne_last (fun he => by
    have H' := congrArg Fin.val he
    simp at H'
    omega),ringIndex_pair,ringIndex_pair]
  rfl

theorem ring_two_neighbours (hd : 2 ≤ Fintype.card A) (a : A) (b : Bool) :
    ∃! q : A × Bool, q ≠ (a,!b) ∧ RingAdj hd (a,b) q := by
  let e := ringIndex hd
  let u := e (a,b)
  have he : u+1 ≠ u-1 := cycle_distinct_nbr (by omega : 2 ≤ 2*Fintype.card A-1) u
  have hn : RingAdj hd (a,b) (a,!b) := by
    cases b
    · exact ring_seam _ _
    · exact ring_symm hd (ring_seam _ _)
  have hm : e (a,!b) = u+1 ∨ e (a,!b) = u-1 := (cycle_iff_nbr _ _).mp hn
  obtain H|H := hm
  · refine ⟨e.symm (u-1),⟨?_,?_⟩,?_⟩
    · intro h
      exact he ((H.symm.trans (congrArg e h).symm).trans (e.apply_symm_apply _))
    · exact (cycle_iff_nbr _ _).mpr (Or.inr (e.apply_symm_apply _))
    · intro y hy
      rcases (cycle_iff_nbr _ _).mp hy.2 with heq|heq
      · exact (hy.1 (e.injective (heq.trans H.symm))).elim
      · exact e.injective (heq.trans (e.apply_symm_apply _).symm)
  · refine ⟨e.symm (u+1),⟨?_,?_⟩,?_⟩
    · intro h
      exact he (((e.apply_symm_apply _).symm.trans (congrArg e h)).trans H)
    · exact (cycle_iff_nbr _ _).mpr (Or.inl (e.apply_symm_apply _))
    · intro y hy
      rcases (cycle_iff_nbr _ _).mp hy.2 with heq|heq
      · exact e.injective (heq.trans (e.apply_symm_apply _).symm)
      · exact (hy.1 (e.injective (heq.trans H.symm))).elim

#print axioms ring_survivor
#print axioms ring_seam
#print axioms ring_two_neighbours
end
end TIR2.AM11.V97
