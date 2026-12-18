import TIR3CP14Traversal
import TIR3CP14ScanBudget
import M07V80OrderEar
import M08V88BuildLocal

namespace TIR3.CP14Traversal
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

def filteredLink (nbr : V → Finset V) (allowed : Finset V) (x y : V) : Prop :=
  x ∈ allowed ∧ y ∈ allowed ∧ y ∈ nbr x

theorem reach_filtered_iff (nbr : V → Finset V) (allowed : Finset V) {r x : V}
    (hr : r ∈ allowed) :
    Reach (fun v => nbr v ∩ allowed) r x ↔
      Relation.ReflTransGen (filteredLink nbr allowed) r x := by
  constructor
  · intro h
    suffices H : x ∈ allowed ∧ Relation.ReflTransGen (filteredLink nbr allowed) r x from H.2
    induction h with
    | start => exact ⟨hr,.refl⟩
    | step _ hu ih =>
      obtain ⟨hn,ha⟩ := Finset.mem_inter.mp hu
      exact ⟨ha,ih.2.tail ⟨ih.1,ha,hn⟩⟩
  · intro h
    induction h with
    | refl => exact Reach.start
    | tail _ hu ih => exact Reach.step ih (Finset.mem_inter.mpr ⟨hu.2.2,hu.2.1⟩)

theorem filtered_reach_symm (nbr : V → Finset V) (allowed : Finset V)
    (hs : ∀ a b, b ∈ nbr a → a ∈ nbr b) {x y : V}
    (h : Relation.ReflTransGen (filteredLink nbr allowed) x y) :
    Relation.ReflTransGen (filteredLink nbr allowed) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hu ih => exact (Relation.ReflTransGen.single ⟨hu.2.1,hu.1,hs _ _ hu.2.2⟩).trans ih

theorem reachable_scan_connected_iff (nbr : V → Finset V) (allowed : Finset V)
    (hs : ∀ a b, b ∈ nbr a → a ∈ nbr b) {r : V} (hr : r ∈ allowed) :
    ∃ tr t, Trace (fun x => nbr x ∩ allowed) (initial r) tr t ∧
      t.scanned = t.seen ∧ tr.Nodup ∧ tr.length ≤ Fintype.card V ∧
      (allowed ⊆ t.scanned ↔
        ∀ x ∈ allowed, ∀ y ∈ allowed, Relation.ReflTransGen (filteredLink nbr allowed) x y) := by
  obtain ⟨tr,t,htrace,heq,hreach,hnodup,hlen⟩ :=
    reachable_scan (fun x => nbr x ∩ allowed) r
  have H (x : V) : x ∈ t.scanned ↔ Relation.ReflTransGen (filteredLink nbr allowed) r x := by
    rw [heq,hreach,reach_filtered_iff nbr allowed hr]
  refine ⟨tr,t,htrace,heq,hnodup,hlen,?_⟩
  constructor
  · intro hc x hx y hy
    exact (filtered_reach_symm nbr allowed hs ((H x).mp (hc hx))).trans ((H y).mp (hc hy))
  · intro hc x hx
    exact (H x).mpr (hc r hr x hx)
end TIR3.CP14Traversal

open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators

namespace TIR3.CP14TraversalBridge
open TIR3.CP14Traversal
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E}

def physicalNeighbors (N : Numbering (adj := Adjacent G)) (x : V) : Finset V :=
  Finset.univ.image (N.nbr x)

theorem mem_physicalNeighbors (N : Numbering (adj := Adjacent G)) (x y : V) :
    y ∈ physicalNeighbors N x ↔ Adjacent G x y := by
  simp only [physicalNeighbors,Finset.mem_image,Finset.mem_univ,true_and]
  exact (N.adjNbr x y).symm

theorem physicalNeighbors_three (N : Numbering (adj := Adjacent G)) (x : V) :
    (physicalNeighbors N x).card = 3 := by
  rw [physicalNeighbors,Finset.card_image_of_injective _ (N.inject x)]
  simp

/-- A legal, bounded trace on the actual cubic network decides whether
 deleting the two adjacent endpoints disconnects it. -/
theorem separator_deletion_scan (N : Numbering (adj := Adjacent G)) {u v : V}
    (huv : Adjacent G u v) :
    let A := (Finset.univ : Finset V).filter (fun x => x ≠ u ∧ x ≠ v)
    ∃ r ∈ A, ∃ tr t, Trace (fun x => physicalNeighbors N x ∩ A) (initial r) tr t ∧
      t.scanned = t.seen ∧ tr.Nodup ∧ tr.length ≤ Fintype.card V ∧
      (SplitEdge (Adjacent G) u v ↔ ¬ A ⊆ t.scanned) := by
  classical
  let A := (Finset.univ : Finset V).filter (fun x => x ≠ u ∧ x ≠ v)
  have ha (x : V) : x ∈ A ↔ DeleteTwo u v x := by simp [A,DeleteTwo]
  have root : ∃ r, r ∈ A := by
    by_cases h : N.nbr u 0 = v
    · have hne : N.nbr u 1 ≠ v := by
        intro he
        exact (by decide : (1 : Fin 3) ≠ 0) (N.inject u (he.trans h.symm))
      exact ⟨N.nbr u 1,(ha _).mpr ⟨(adjPort N u 1).1.symm,hne⟩⟩
    · exact ⟨N.nbr u 0,(ha _).mpr ⟨(adjPort N u 0).1.symm,h⟩⟩
  have hs : ∀ a b, b ∈ physicalNeighbors N a → a ∈ physicalNeighbors N b := by
    intro a b h
    exact (mem_physicalNeighbors N b a).mpr
      (adjacent_symm G ((mem_physicalNeighbors N a b).mp h))
  obtain ⟨r,hr⟩ := root
  obtain ⟨tr,t,htrace,heq,hnodup,hlen,hcrit⟩ :=
    reachable_scan_connected_iff (physicalNeighbors N) A hs hr
  have he : filteredLink (physicalNeighbors N) A =
      Link (Adjacent G) (DeleteTwo u v) := by
    funext x y
    apply propext
    simp only [filteredLink,Link,ha,mem_physicalNeighbors]
  have hconn : A ⊆ t.scanned ↔ Conn (Adjacent G) (DeleteTwo u v) := by
    rw [he] at hcrit
    constructor
    · intro H x y hx hy
      exact hcrit.mp H x ((ha x).mpr hx) y ((ha y).mpr hy)
    · intro H
      exact hcrit.mpr (fun x hx y hy => H x y ((ha x).mp hx) ((ha y).mp hy))
  refine ⟨r,hr,tr,t,htrace,heq,hnodup,hlen,?_⟩
  change (Adjacent G u v ∧ ¬ Conn (Adjacent G) (DeleteTwo u v)) ↔ ¬ A ⊆ t.scanned
  exact ⟨fun h hc => h.2 (hconn.mp hc),fun h => ⟨huv,fun hc => h (hconn.mpr hc)⟩⟩

end TIR3.CP14TraversalBridge

#print axioms TIR3.CP14TraversalBridge.separator_deletion_scan
