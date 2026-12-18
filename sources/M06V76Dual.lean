import M06V76Rank

open scoped BigOperators
namespace M06V76

section
variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
  [DecidableEq V] [DecidableEq E] [DecidableEq P]
variable (src dst : E → V) (left right : E → P)

def atVertex (v : V) : Finset E := Finset.univ.filter fun e => src e = v ∨ dst e = v
def inFace (p : P) : Finset E := Finset.univ.filter fun e => left e = p ∨ right e = p
def atFaceVertex (v : V) (p : P) : Finset E := atVertex src dst v ∩ inFace left right p

theorem dual_at_vertex
    (cubic : ∀ v, (atVertex src dst v).card = 3)
    (two : ∀ v p, (atFaceVertex src dst left right v p).Nonempty →
      (atFaceVertex src dst left right v p).card = 2)
    (v : V) (p q : P)
    (hp : (atFaceVertex src dst left right v p).Nonempty)
    (hq : (atFaceVertex src dst left right v q).Nonempty) :
    Relation.ReflTransGen (dualAdj left right) p q := by
  by_cases he : p=q
  · subst q; exact .refl
  · let A := atFaceVertex src dst left right v p
    let B := atFaceVertex src dst left right v q
    have hu : (A ∪ B).card ≤ 3 := by
      rw [← cubic v]
      apply Finset.card_le_card
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (Finset.mem_inter.mp hi).1
      · exact (Finset.mem_inter.mp hi).1
    have hAB := Finset.card_union_add_card_inter A B
    have hA : A.card = 2 := two v p hp
    have hB : B.card = 2 := two v q hq
    have hc : 0 < (A ∩ B).card := by omega
    obtain ⟨e,he'⟩ := Finset.card_pos.mp hc
    have hp' : e ∈ atFaceVertex src dst left right v p := (Finset.mem_inter.mp he').1
    have hq' : e ∈ atFaceVertex src dst left right v q := (Finset.mem_inter.mp he').2
    have hp'' := (Finset.mem_inter.mp hp').2
    have hq'' := (Finset.mem_inter.mp hq').2
    simp only [inFace, Finset.mem_filter, Finset.mem_univ, true_and] at hp'' hq''
    apply Relation.ReflTransGen.single
    refine ⟨e,?_⟩
    rcases hp'' with hh | hh <;> rcases hq'' with hh' | hh'
    · exact (he (hh.symm.trans hh')).elim
    · exact Or.inl ⟨hh,hh'⟩
    · exact Or.inr ⟨hh',hh⟩
    · exact (he (hh.symm.trans hh')).elim

/-- Connectivity of the projected dual follows from cubicity and degree two at each
represented face/vertex pair; no planar embedding is used. -/
theorem dual_connected
    (con : ∀ i j, Relation.ReflTransGen (dualAdj src dst) i j)
    (cubic : ∀ v, (atVertex src dst v).card = 3)
    (two : ∀ v p, (atFaceVertex src dst left right v p).Nonempty →
      (atFaceVertex src dst left right v p).card = 2)
    (face_nonempty : ∀ p, (inFace left right p).Nonempty) :
    ∀ p q, Relation.ReflTransGen (dualAdj left right) p q := by
  have hedge (e : E) (v : V) (hv : src e = v ∨ dst e = v) :
      (atFaceVertex src dst left right v (left e)).Nonempty := by
    refine ⟨e,?_⟩
    simp [atFaceVertex, atVertex, inFace, hv]
  have travel (u v : V) (h : Relation.ReflTransGen (dualAdj src dst) u v) :
      ∀ p q, (atFaceVertex src dst left right u p).Nonempty →
        (atFaceVertex src dst left right v q).Nonempty →
        Relation.ReflTransGen (dualAdj left right) p q := by
    induction h with
    | refl => exact dual_at_vertex src dst left right cubic two _
    | @tail j k _ hstep ih =>
      intro p q hp hq
      obtain ⟨e, he | he⟩ := hstep
      · exact (ih p (left e) hp (hedge e j (Or.inl he.1))).trans
          (dual_at_vertex src dst left right cubic two k (left e) q (hedge e k (Or.inr he.2)) hq)
      · exact (ih p (left e) hp (hedge e j (Or.inr he.2))).trans
          (dual_at_vertex src dst left right cubic two k (left e) q (hedge e k (Or.inl he.1)) hq)
  intro p q
  obtain ⟨e,he⟩ := face_nonempty p
  obtain ⟨f,hf⟩ := face_nonempty q
  apply travel _ _ (con (src e) (src f)) p q
  · exact ⟨e,Finset.mem_inter.mpr ⟨by simp [atVertex],he⟩⟩
  · exact ⟨f,Finset.mem_inter.mpr ⟨by simp [atVertex],hf⟩⟩
end

#print axioms dual_at_vertex
#print axioms dual_connected
end M06V76
