import AM11V97Assembly

open TIR2.AM11.V97

namespace CP07V97.AM11
noncomputable section
open Classical

def pathGraph (m : Nat) : SimpleGraph (Fin (m+1)) where
  Adj u v := u.val+1 = v.val ∨ v.val+1 = u.val
  symm _ _ h := h.symm
  loopless u h := by change _ ∨ _ at h; omega

def pathEdge (m : Nat) (i : Fin m) : (pathGraph m).edgeSet :=
  ⟨s(i.castSucc,i.succ), by left; rfl⟩

theorem pathEdge_injective (m : Nat) : Function.Injective (pathEdge m) := by
  intro i j h
  have he := congrArg Subtype.val h
  change s(i.castSucc,i.succ) = s(j.castSucc,j.succ) at he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨a,b⟩|⟨a,b⟩
  · exact Fin.ext (congrArg (fun x : Fin (m+1) => x.val) a)
  · have H0 := congrArg Fin.val a
    have H1 := congrArg Fin.val b
    change i.val = j.val + 1 at H0
    change i.val + 1 = j.val at H1
    omega

theorem pathEdge_surjective (m : Nat) : Function.Surjective (pathEdge m) := by
  intro e
  obtain ⟨a,b,h⟩ : ∃ a b, e.val = s(a,b) :=
    Sym2.ind (fun u v => ⟨u,v,rfl⟩) e.val
  have ee := e.property
  rw [h] at ee
  change a.val+1 = b.val ∨ b.val+1 = a.val at ee
  rcases ee with hn|hn
  · have lt : a.val < m := by have := b.isLt; omega
    refine ⟨⟨a.val,lt⟩,Subtype.ext ?_⟩
    change s(Fin.castSucc ⟨a.val,lt⟩, Fin.succ ⟨a.val,lt⟩) = e.val
    rw [h]
    exact congrArg₂ (fun x y => s(x,y)) (Fin.ext rfl) (Fin.ext hn)
  · have lt : b.val < m := by have := a.isLt; omega
    refine ⟨⟨b.val,lt⟩,Subtype.ext ?_⟩
    change s(Fin.castSucc ⟨b.val,lt⟩, Fin.succ ⟨b.val,lt⟩) = e.val
    have H₁ : Fin.castSucc ⟨b.val,lt⟩ = b := Fin.ext rfl
    have H₂ : Fin.succ ⟨b.val,lt⟩ = a := Fin.ext hn
    rw [H₁,H₂,h]
    exact Sym2.eq_swap

def pathEdgeEquiv (m : Nat) : Fin m ≃ (pathGraph m).edgeSet :=
  Equiv.ofBijective (pathEdge m) ⟨pathEdge_injective m,pathEdge_surjective m⟩

theorem path_card_edges (m : Nat) : Fintype.card (pathGraph m).edgeSet = m := by
  rw [← Fintype.card_congr (pathEdgeEquiv m), Fintype.card_fin]

theorem pathEdge_incident (m : Nat) (j : Fin (m+1)) (i : Fin m) :
    j ∈ ((pathEdge m i).val) ↔ j.val = i.val ∨ j.val = i.val+1 := by
  change j ∈ s(i.castSucc,i.succ) ↔ _
  rw [Sym2.mem_iff]
  exact ⟨fun h => h.imp (congrArg Fin.val) (congrArg Fin.val),
    fun h => h.imp Fin.ext Fin.ext⟩

theorem path_pos (m : Nat) (hm : 0 < m) (j : Fin (m+1)) :
    0 < Fintype.card (Inc (pathGraph m) j) := by
  apply Fintype.card_pos_iff.mpr
  by_cases hj : j.val < m
  · exact ⟨⟨pathEdge m ⟨j.val,hj⟩,(pathEdge_incident m _ _).mpr (.inl rfl)⟩⟩
  · have lt : m-1 < m := by omega
    exact ⟨⟨pathEdge m ⟨m-1,lt⟩,(pathEdge_incident m _ _).mpr (.inr (by change j.val = (m-1)+1; have := j.isLt; omega))⟩⟩

theorem path_connected (m : Nat) : (pathGraph m).Connected := by
  refine ⟨fun u v => ?_⟩
  have H (v : Fin (m+1)) : (pathGraph m).Reachable 0 v := by
    let P (k : Nat) : Prop := ∀ j : Fin (m+1), j.val = k → (pathGraph m).Reachable 0 j
    have all : ∀ k, P k := by
      intro k; induction k with
      | zero => intro j h; have h' : j = 0 := Fin.ext h; subst j; exact .rfl
      | succ k ih =>
        intro j hj
        have hkl : k < m+1 := by have := j.isLt; omega
        exact (ih ⟨k,hkl⟩ rfl).trans (SimpleGraph.Adj.reachable (Or.inl hj.symm))
    exact all v.val v rfl
  exact (H u).symm.trans (H v)

theorem path_bridge (m : Nat) (e : (pathGraph m).edgeSet) : (pathGraph m).IsBridge e.val := by
  obtain ⟨i,rfl⟩ := pathEdge_surjective m e
  change (pathGraph m).IsBridge s(i.castSucc,i.succ)
  refine SimpleGraph.isBridge_iff.mpr ⟨Or.inl rfl,?_⟩
  intro h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have stays {u v} (h : Relation.ReflTransGen
      ((pathGraph m) \ SimpleGraph.fromEdgeSet ({s(i.castSucc,i.succ)} : Set (Sym2 (Fin (m+1))))).Adj u v)
      (hu : u.val ≤ i.val) : v.val ≤ i.val := by
    induction h with
    | refl => exact hu
    | @tail a b _ e ih =>
      have ha := ih
      by_contra! hb
      rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj] at e
      have hh : a.val+1 = b.val ∨ b.val+1 = a.val := e.1
      have H₁ : a = i.castSucc := Fin.ext (by change _ = i.val; omega)
      have H₂ : b = i.succ := Fin.ext (by change _ = i.val+1; omega)
      have hne : a ≠ b := by
        intro E
        have H := congrArg Fin.val E
        rw [H₁,H₂] at H
        change i.val = i.val+1 at H
        omega
      exact e.2 ⟨by simp [H₁,H₂], hne⟩
  have H := stays h (by rfl)
  change i.val+1 ≤ i.val at H
  omega

theorem path_leaf_iff (m : Nat) (hm : 0 < m) (j : Fin (m+1)) :
    Fintype.card (Inc (pathGraph m) j) = 1 ↔ j.val = 0 ∨ j.val = m := by
  rw [Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨e,he⟩
    by_contra! hn
    have hjm : j.val < m := by have := j.isLt; omega
    let a : Fin m := ⟨j.val-1,by omega⟩
    let b : Fin m := ⟨j.val,hjm⟩
    let x : Inc (pathGraph m) j := ⟨pathEdge m a,(pathEdge_incident m _ _).mpr (.inr (by dsimp [a]; omega))⟩
    let y : Inc (pathGraph m) j := ⟨pathEdge m b,(pathEdge_incident m _ _).mpr (.inl rfl)⟩
    have heq : a = b := pathEdge_injective m (congrArg Subtype.val ((he x).trans (he y).symm))
    have hu := congrArg Fin.val heq
    change j.val - 1 = j.val at hu
    omega
  · rintro (hj|hj)
    · let i : Fin m := ⟨0,hm⟩
      let x : Inc (pathGraph m) j := ⟨pathEdge m i,(pathEdge_incident m _ _).mpr (.inl hj)⟩
      refine ⟨x,?_⟩
      intro y
      obtain ⟨w,hw⟩ := pathEdge_surjective m y.val
      have H : j.val = w.val ∨ j.val = w.val+1 :=
        (pathEdge_incident m j w).mp (hw.symm ▸ y.property)
      have eq : w = i := Fin.ext (by change _ = 0; omega)
      exact Subtype.ext (hw.symm.trans (congrArg (pathEdge m) eq))
    · let i : Fin m := ⟨m-1,by omega⟩
      let x : Inc (pathGraph m) j := ⟨pathEdge m i,(pathEdge_incident m _ _).mpr (.inr (by dsimp [i]; omega))⟩
      refine ⟨x,?_⟩
      intro y
      obtain ⟨w,hw⟩ := pathEdge_surjective m y.val
      have H : j.val = w.val ∨ j.val = w.val+1 :=
        (pathEdge_incident m j w).mp (hw.symm ▸ y.property)
      have eq : w = i := Fin.ext (by have := w.isLt; change _ = m-1; omega)
      exact Subtype.ext (hw.symm.trans (congrArg (pathEdge m) eq))

def firstPathLeaf (m : Nat) (hm : 0 < m) : Leaf (pathGraph m) :=
  ⟨0,(path_leaf_iff m hm 0).mpr (.inl rfl)⟩

theorem path_card_leaves (m : Nat) (hm : 0 < m) : Fintype.card (Leaf (pathGraph m)) = 2 := by
  let a := firstPathLeaf m hm
  let b : Leaf (pathGraph m) := ⟨Fin.last m,(path_leaf_iff m hm (Fin.last m)).mpr (.inr rfl)⟩
  let f (z : Bool) := if z then a else b
  have ne : a ≠ b := by
    intro h
    have e := congrArg (fun x : Leaf (pathGraph m) => x.val.val) h
    change 0 = m at e
    omega
  have inj : Function.Injective f := by intro x y he; cases x <;> cases y <;> simp [f,ne,ne.symm] at he ⊢
  have sur : Function.Surjective f := by
    intro u
    rcases (path_leaf_iff m hm u.val).mp u.property with H|H
    · exact ⟨true,Subtype.ext (Fin.ext H.symm)⟩
    · exact ⟨false,Subtype.ext (Fin.ext H.symm)⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Fintype.card_bool]

end
end CP07V97.AM11

#print axioms CP07V97.AM11.path_card_edges
#print axioms CP07V97.AM11.path_bridge
#print axioms CP07V97.AM11.path_card_leaves
