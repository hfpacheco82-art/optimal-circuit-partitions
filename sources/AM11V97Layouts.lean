import AM11V97Ring
import AM11V97DiamondLeaf
import AM11V97Glue

namespace TIR2.AM11.V97
open TIR2.V88.Separators
local notation "Reach" => Relation.ReflTransGen
noncomputable section
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J] (T : SimpleGraph J)
variable [Fintype T.edgeSet]

abbrev Inc (j : J) := {e : T.edgeSet // j ∈ (e : Sym2 J)}
abbrev Leaf := {j : J // Fintype.card (Inc T j)=1}
abbrev PV := (T.edgeSet × Bool) ⊕ (Leaf T × Fin 4)

def owns (j : J) : PV T → Prop
  | .inl (e,_) => j ∈ (e : Sym2 J)
  | .inr (l,_) => j = l.val

abbrev Owned (j : J) := {x : PV T // owns T j x}

def ifc (e : T.edgeSet) (b : Bool) : PV T := .inl (e,b)

def locSeam (j : J) (e : Inc T j) (b : Bool) : Owned T j := ⟨ifc T e.val b,e.property⟩

def loInt (l : Leaf T) (k : Fin 4) : Owned T l.val :=
  ⟨.inr (l,k),rfl⟩

def ringEquiv (j : J) (h : Fintype.card (Inc T j) ≠ 1) :
    (Inc T j × Bool) ≃ Owned T j where
  toFun p := locSeam T j p.1 p.2
  invFun x := by
    rcases x with ⟨p|p,hp⟩
    · exact (⟨p.1,hp⟩,p.2)
    · exact (h (hp ▸ p.1.property)).elim
  left_inv := by
    intro x; rfl
  right_inv := by
    rintro ⟨p|p,hp⟩
    · rfl
    · exact (h (hp ▸ p.1.property)).elim

def leafRaw (l : Leaf T) (e : Inc T l.val) :
    (Bool ⊕ Fin 4) → Owned T l.val
  | .inl b => locSeam T l.val e b
  | .inr k => loInt T l k

theorem leaf_all_inc (l : Leaf T) (e f : Inc T l.val) : e = f :=
  (Fintype.card_le_one_iff.mp l.property.le) e f

def leafEquiv (l : Leaf T) (e : Inc T l.val) :
    (Bool ⊕ Fin 4) ≃ Owned T l.val := by
  refine Equiv.ofBijective (leafRaw T l e) ⟨?_,?_⟩
  · intro x y he
    cases x <;> cases y <;> simpa [leafRaw,locSeam,loInt,ifc] using congrArg Subtype.val he
  · rintro ⟨⟨f,b⟩|⟨v,k⟩,hp⟩
    · have he := leaf_all_inc T l e ⟨f,hp⟩
      exact ⟨.inl b,Subtype.ext (by simp [leafRaw,locSeam,ifc,he])⟩
    · have H : l = v := Subtype.ext hp
      exact ⟨.inr k,Subtype.ext (by simp [leafRaw,loInt,H])⟩

def leafIdx (l : Leaf T) (e : Inc T l.val) : Owned T l.val ≃ Fin 6 :=
  (leafEquiv T l e).symm.trans ((Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)).trans finSumFinEquiv)

theorem leafIdx_seam (l : Leaf T) (e f : Inc T l.val) (b : Bool) :
    leafIdx T l e (locSeam T l.val f b) = leafSeam b := by
  have hh : locSeam T l.val f b = (leafEquiv T l e) (.inl b) := by
    rw [leaf_all_inc T l f e]
    rfl
  rw [hh]
  simp only [leafIdx,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases b <;> rfl

theorem leafIdx_int (l : Leaf T) (e : Inc T l.val) (k : Fin 4) :
    leafIdx T l e (loInt T l k) = Fin.natAdd 2 k := by
  have hh : loInt T l k = (leafEquiv T l e) (.inr k) := rfl
  rw [hh]
  simp only [leafIdx,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

private theorem eq_of_own_val {j : J} {x y : Owned T j} (h : x.val = y.val) : x = y := Subtype.ext h

/-- Each component has a genuinely specified local graph on exactly its owned
physical vertices, with the local degrees and cut robustness used in gluing. -/
structure Layout (j : J) where
  adj : Owned T j → Owned T j → Prop
  symm : Symmetric adj
  irr : Irreflexive adj
  survivor : ∀ d, Conn adj (fun x => x ≠ d)
  connected : Conn adj (fun _ => True)
  seam : ∀ (e : Inc T j), adj (locSeam T j e false) (locSeam T j e true)
  sideNeighbour : ∀ (e : Inc T j) (b : Bool),
    ∃! q, q ≠ locSeam T j e (!b) ∧ adj (locSeam T j e b) q
  interior : ∀ (x : Owned T j), (∃ l k, x.val = Sum.inr (l,k)) →
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ y, adj x y ↔ y=a ∨ y=b ∨ y=c

private def pullReach {A B : Type*} (e : A ≃ B)
    {r : B → B → Prop} {P : A → Prop} {x y : A}
    (h : Reach (Link r (P ∘ e.symm)) (e x) (e y)) :
    Reach (Link (fun a b => r (e a) (e b)) P) x y := by
  have hh := reach_map e.symm (S := Link (fun a b => r (e a) (e b)) P) (by
    intro a b h
    exact ⟨h.1,h.2.1,by simpa only [e.apply_symm_apply] using h.2.2⟩) h
  simpa only [e.symm_apply_apply] using hh

private theorem pullSurv {A B : Type*} (e : A ≃ B) {r : B → B → Prop}
    (h : ∀ d, Conn r (fun x => x ≠ d)) :
    ∀ d, Conn (fun a b => r (e a) (e b)) (fun x => x ≠ d) := by
  intro d x y hx hy
  have H := h (e d) (e x) (e y) (fun hh => hx (e.injective hh)) (fun hh => hy (e.injective hh))
  apply pullReach e (P := fun a => a ≠ d)
  exact link_mono _ (by intro a ha h'; exact ha (by rw [← h',e.apply_symm_apply])) H

private theorem pullConn {A B : Type*} (e : A ≃ B) {r : B → B → Prop}
    (h : Conn r (fun _ => True)) :
    Conn (fun a b => r (e a) (e b)) (fun _ => True) :=
  fun x y _ _ => pullReach e (h (e x) (e y) trivial trivial)

def ringLayout (j : J) (h : 2 ≤ Fintype.card (Inc T j)) : Layout T j := by
  let e := (ringEquiv T j (by omega)).symm
  have hh (f : Inc T j) (b : Bool) : e (locSeam T j f b) = (f,b) :=
    (ringEquiv T j (by omega)).symm_apply_apply (f,b)
  refine ⟨fun u v => RingAdj h (e u) (e v),fun _ _ h' => ring_symm h h',
    fun u hu => ring_irrefl h (e u) hu,pullSurv e (ring_survivor h),
    pullConn e (ring_conn h),?_,?_,?_⟩
  · intro f; rw [hh,hh]; exact ring_seam h f
  · intro f b
    change ∃! q, q ≠ locSeam T j f (!b) ∧ RingAdj h (e (locSeam T j f b)) (e q)
    rw [hh]
    have H := ring_two_neighbours h f b
    obtain ⟨q,hq,huniq⟩ := H
    exact ⟨e.symm q,⟨fun eq => hq.1 ((e.apply_symm_apply _).symm.trans
      ((congrArg e eq).trans (hh _ _))),by simpa only [e.apply_symm_apply] using hq.2⟩,
      fun y hy => e.injective ((huniq (e y) ⟨fun he => hy.1 (e.injective (he.trans (hh _ _).symm)),
        hy.2⟩).trans (e.apply_symm_apply _).symm)⟩
  · rintro ⟨x,hx⟩ ⟨l,k,rfl⟩
    exact (by omega : Fintype.card (Inc T j) ≠ 1) (hx ▸ l.property) |>.elim

def leafLayout (l : Leaf T) (e : Inc T l.val) : Layout T l.val := by
  let f := leafIdx T l e
  have hh (e' : Inc T l.val) (b : Bool) : f (locSeam T l.val e' b) = leafSeam b :=
    leafIdx_seam T l e e' b
  refine ⟨fun u v => LeafAdj (f u) (f v),fun _ _ h => leaf_symm h,
    fun u hu => leaf_irrefl (f u) hu,pullSurv f leaf_survivor,pullConn f leaf_connected,?_,?_,?_⟩
  · intro e'; rw [hh,hh]; decide
  · intro e' b
    change ∃! q, q ≠ locSeam T l.val e' (!b) ∧ LeafAdj (f (locSeam T l.val e' b)) (f q)
    rw [hh]
    refine ⟨f.symm (leafOther b),⟨?_,?_⟩,?_⟩
    · intro he
      exact leaf_other_not_seam b (!b) ((f.apply_symm_apply _).symm.trans ((congrArg f he).trans (hh _ _)))
    · apply (leaf_seam_neighbors _ _).mpr
      exact .inr (f.apply_symm_apply _)
    · intro y hy
      rcases (leaf_seam_neighbors _ _).mp hy.2 with he | he
      · exact (hy.1 (f.injective (he.trans (hh _ _).symm))).elim
      · exact f.injective (he.trans (f.apply_symm_apply _).symm)
  · intro x h
    obtain ⟨l',k,hk⟩ := h
    have H : l' = l := Subtype.ext (show l.val = l'.val from by
      have hx := x.property
      rwa [hk] at hx).symm
    subst l'
    have hX : x = loInt T l k := Subtype.ext hk
    have hle : 2 ≤ (f x).val := by
      rw [hX,show f (loInt T l k) = Fin.natAdd 2 k from leafIdx_int T l e k]
      simp
    obtain ⟨a,b,c,hab,hac,hbc,hdeg⟩ := leaf_interior_degree _ hle
    refine ⟨f.symm a,f.symm b,f.symm c,fun h => hab (f.symm.injective h),
      fun h => hac (f.symm.injective h),fun h => hbc (f.symm.injective h),?_⟩
    intro y
    change LeafAdj (f x) (f y) ↔ _
    rw [hdeg]
    have hF (v : Fin 6) : f y = v ↔ y = f.symm v :=
      ⟨fun h => f.injective (h.trans (f.apply_symm_apply _).symm),fun h => h ▸ f.apply_symm_apply _⟩
    simp only [hF]

def chooseLayout (hpos : ∀ j, 0 < Fintype.card (Inc T j)) (j : J) : Layout T j := by
  classical
  by_cases h : Fintype.card (Inc T j)=1
  · let l : Leaf T := ⟨j,h⟩
    haveI : Nonempty (Inc T j) := Fintype.card_pos_iff.mp (hpos j)
    exact leafLayout T l (Classical.choice inferInstance)
  · exact ringLayout T j (by have := hpos j; omega)

theorem leaf_model_opening (hpos : ∀ j, 0 < Fintype.card (Inc T j)) (l : Leaf T) :
    (chooseLayout T hpos l.val).adj (loInt T l 1) (loInt T l 2) := by
  classical
  unfold chooseLayout
  rw [dif_pos l.property]
  change LeafAdj (leafIdx T l _ (loInt T l 1)) (leafIdx T l _ (loInt T l 2))
  rw [leafIdx_int,leafIdx_int]
  exact leaf_opening

#print axioms chooseLayout
#print axioms leaf_model_opening
end
end TIR2.AM11.V97
