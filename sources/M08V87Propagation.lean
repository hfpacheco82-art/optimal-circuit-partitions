import M08V87Weighted

namespace TIR2.V87

/-- Literal incidence numbering of the two-port graph, with both external
    incidences numbered zero. No connectivity of the punctured graph is built in. -/
structure OpenIncidences (V : Type*) where
  left : V
  right : V
  different : left ≠ right
  mate : V → Fin 3 → V → Fin 3 → Prop
  symmetric : ∀ {v i w j}, mate v i w j → mate w j v i
  loopless : ∀ {v i j}, ¬ mate v i v j
  uniquePartner : ∀ {v i w j w' j'}, mate v i w j → mate v i w' j' → w = w' ∧ j = j'
  simple : ∀ {v i w j i' j'}, mate v i w j → mate v i' w j' → i = i' ∧ j = j'
  ports : ∀ v i, (¬ (∃ w j, mate v i w j)) ↔ i = 0 ∧ (v = left ∨ v = right)

namespace OpenIncidences
variable {V : Type*} (B : OpenIncidences V)

def adj (v w : V) : Prop := ∃ i j, B.mate v i w j
def capAdj (v w : V) : Prop := B.adj v w ∨ (v = B.left ∧ w = B.right) ∨ (v = B.right ∧ w = B.left)
def avoids (u v : V) (w : V) : Prop := w ≠ u ∧ w ≠ v
def outside (u v : V) (a b : V) : Prop := avoids u v a ∧ avoids u v b ∧ B.capAdj a b

def pointed (u v : V) : Prop :=
  ∀ a b, avoids u v a → avoids u v b → Relation.ReflTransGen (B.outside u v) a b

lemma adj_symm {v w : V} (h : B.adj v w) : B.adj w v := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,B.symmetric h⟩

lemma high_has_mate (v : V) (i : Fin 3) (hi : i ≠ 0) : ∃ w j, B.mate v i w j := by
  classical
  by_contra hn
  exact hi ((B.ports v i).mp hn).1

lemma port_survives {u v : V} (notClosed : ¬ ((u = B.left ∧ v = B.right) ∨ (u = B.right ∧ v = B.left))) :
    avoids u v B.left ∨ avoids u v B.right := by
  classical
  by_contra h
  have get (w : V) (hw : ¬ avoids u v w) : w = u ∨ w = v := by
    unfold avoids at hw
    push_neg at hw
    by_cases h : w = u
    · exact .inl h
    · exact .inr (hw h)
  rcases get B.left (fun hL => h (.inl hL)) with hL|hL <;>
    rcases get B.right (fun hR => h (.inr hR)) with hR|hR
  · exact B.different (hL.trans hR.symm)
  · exact notClosed (Or.inl ⟨hL.symm,hR.symm⟩)
  · exact notClosed (Or.inr ⟨hR.symm,hL.symm⟩)
  · exact B.different (hL.trans hR.symm)

end OpenIncidences

/-- Local slices of the same real column measure, imposing only what the
literal incidence gluing forces on reads. -/
structure PropagationData {V : Type*} (B : OpenIncidences V) where
  localMass : V → Raw
  onEdge : ∀ {v i w j}, B.mate v i w j →
    (localMass v).closedFlag i = (localMass w).closedFlag j ∧
    (localMass v).excess i = (localMass w).excess j
  boundaryA : ∀ v, v = B.left ∨ v = B.right → (localMass v).closedFlag 0 = 0

namespace PropagationData
open OpenIncidences
variable {V : Type*} {B : OpenIncidences V} (F : PropagationData B)

def canonical (v : V) : Prop := (F.localMass v).Canonical
def allZero (v : V) : Prop := (F.localMass v).excess 1 = 0 ∧ (F.localMass v).excess 2 = 0

lemma canonical_port (v : V) (hv : v = B.left ∨ v = B.right) (hz : F.allZero v) :
    F.canonical v :=
  (F.localMass v).canonical_of_zero_closedFlag 0 (F.boundaryA v hv) (fun _ => hz)

lemma advance {v i w j} (hm : B.mate v i w j) (hv : F.canonical v)
    (hz : j = 0 → F.allZero w) : F.canonical w := by
  have ha := (F.onEdge hm).1
  rw [(hv.2.2 i).1] at ha
  exact (F.localMass w).canonical_of_zero_closedFlag j ha.symm hz

theorem zero_all_vertices (hb : ∀ v, Relation.ReflTransGen B.adj B.left v)
    (h0 : ∀ v, F.allZero v) : ∀ v, F.canonical v := by
  intro v
  induction hb v with
  | refl => exact F.canonical_port _ (.inl rfl) (h0 _)
  | tail _ hxy ih =>
      obtain ⟨i,j,hij⟩ := hxy
      exact F.advance hij ih (fun _ => h0 _)

/-- Support of at most the single physical edge (uv), without assuming
that all other mass or closed flags are zero. -/
def singletonData (u v : V) (i j : Fin 3) : Prop :=
  0 < (F.localMass u).excess i ∧
  ∀ w k, ¬ ((w = u ∧ k = i) ∨ (w = v ∧ k = j)) → (F.localMass w).excess k = 0

lemma zeroOutside {u v i j w} (hs : F.singletonData u v i j)
    (hw : avoids u v w) : F.allZero w :=
  ⟨hs.2 w 1 (by simp [hw.1,hw.2]),hs.2 w 2 (by simp [hw.1,hw.2])⟩

lemma outside_canonical {u v i j} (hs : F.singletonData u v i j)
    (hcon : B.pointed u v) (notClosed : ¬ ((u = B.left ∧ v = B.right) ∨ (u = B.right ∧ v = B.left))) :
    ∀ w, avoids u v w → F.canonical w := by
  have across (port w : V) (hp : avoids u v port)
      (hport : port = B.left ∨ port = B.right) (hw : avoids u v w) : F.canonical w := by
    induction hcon port w hp hw with
    | refl => exact F.canonical_port port hport (F.zeroOutside hs hp)
    | tail _ hadj ih =>
        rcases hadj with ⟨hx, hy, hxy⟩
        rcases hxy with ⟨i',j',hij⟩ | ⟨_, hR⟩ | ⟨_, hL⟩
        · exact F.advance hij (ih hx) (fun _ => F.zeroOutside hs hy)
        · exact F.canonical_port _ (.inr hR) (F.zeroOutside hs hy)
        · exact F.canonical_port _ (.inl hL) (F.zeroOutside hs hy)
  intro w hw
  rcases B.port_survives notClosed with hL|hR
  · exact across B.left w hL (.inl rfl) hw
  · exact across B.right w hR (.inr rfl) hw

/-- Necessity in v87: a positive singleton excess cannot survive if
the closure minus its two incident vertices is connected. The closure
may traverse the virtual edge (st); both its endpoints are propagation
seeds so no extra connected-component assumption on the open graph is needed. -/
theorem singleton_disconnection {u v i j} (hs : F.singletonData u v i j)
    (he : B.mate u i v j)
    (notClosed : ¬ ((u = B.left ∧ v = B.right) ∨ (u = B.right ∧ v = B.left))) :
    ¬ B.pointed u v := by
  intro hcon
  have hu : i ≠ 0 := by
    intro hi
    have hh := hs.1
    rw [hi, (F.localMass u).minor_excess] at hh
    exact (lt_irrefl _ hh)
  let k : Fin 3 := if i = 1 then 2 else 1
  have hk : k ≠ 0 := by
    dsimp [k]
    split <;> decide
  have hki : k ≠ i := by
    dsimp [k]
    split
    · rename_i h
      rw [h]
      decide
    · exact fun heq => by rename_i hn; exact hn heq.symm
  obtain ⟨w,l,hw⟩ := B.high_has_mate u k hk
  have hwu : w ≠ u := fun h => B.loopless (h ▸ hw)
  have hwv : w ≠ v := by
    intro h
    exact hki (B.simple (h ▸ hw) he).1
  have hc := F.outside_canonical hs hcon notClosed w ⟨hwu,hwv⟩
  have hu' := F.advance (B.symmetric hw) hc (fun h => False.elim (hk h))
  exact (ne_of_gt hs.1) (hu'.2.2 i).2

end PropagationData
end TIR2.V87
