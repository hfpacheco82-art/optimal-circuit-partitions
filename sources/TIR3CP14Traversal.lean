import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

namespace TIR3.CP14Traversal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Iterated reachability for the graph whose adjacency lists are `nbr`.
The same proof works after filtering out forbidden vertices. -/
inductive Reach (nbr : V → Finset V) (root : V) : V → Prop
  | start : Reach nbr root root
  | step {v u : V} : Reach nbr root v → u ∈ nbr v → Reach nbr root u

structure State (V : Type*) where
  scanned : Finset V
  seen : Finset V

def initial (root : V) : State V := ⟨∅, {root}⟩

def advance (nbr : V → Finset V) (s : State V) (v : V) : State V :=
  ⟨insert v s.scanned, s.seen ∪ nbr v⟩

/-- A trace visits one new vertex per step. Each step reads that vertex's
adjacency list and adds its entries to the set of discovered vertices. -/
inductive Trace (nbr : V → Finset V) : State V → List V → State V → Prop
  | nil (s : State V) : Trace nbr s [] s
  | cons {s t : State V} {v : V} {todo : List V} :
      v ∈ s.seen → v ∉ s.scanned → Trace nbr (advance nbr s v) todo t →
      Trace nbr s (v :: todo) t

theorem finish (nbr : V → Finset V) (root : V) (s : State V)
    (ss : s.scanned ⊆ s.seen) (hr : root ∈ s.seen)
    (hconn : ∀ v ∈ s.seen, Reach nbr root v)
    (hc : ∀ v ∈ s.scanned, nbr v ⊆ s.seen) :
    ∃ vs t, Trace nbr s vs t ∧ t.scanned = t.seen ∧
      (∀ v, v ∈ t.seen ↔ Reach nbr root v) ∧
      vs.Nodup ∧ (∀ v ∈ vs, v ∉ s.scanned) ∧
      t.scanned.card = s.scanned.card + vs.length := by
  let goal (fuel : ℕ) := ∀ s : State V, Fintype.card V - s.scanned.card = fuel →
    s.scanned ⊆ s.seen → root ∈ s.seen →
    (∀ v ∈ s.seen, Reach nbr root v) →
    (∀ v ∈ s.scanned, nbr v ⊆ s.seen) →
    ∃ vs t, Trace nbr s vs t ∧ t.scanned = t.seen ∧
      (∀ v, v ∈ t.seen ↔ Reach nbr root v) ∧
      vs.Nodup ∧ (∀ v ∈ vs, v ∉ s.scanned) ∧
      t.scanned.card = s.scanned.card + vs.length
  suffices hh : ∀ fuel, goal fuel from hh _ s rfl ss hr hconn hc
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s hf ss hr hconn hc
    by_cases h : s.scanned = s.seen
    · refine ⟨[],s,Trace.nil s,h,?_,by simp,by simp,by simp⟩
      intro v
      refine ⟨hconn v,?_⟩
      intro hv
      induction hv with
      | start => exact hr
      | step hv hn hi => exact hc _ (h ▸ hi) hn
    · have hp : ¬ s.seen ⊆ s.scanned := fun hh => h (Finset.Subset.antisymm ss hh)
      obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp hp
      let sp := advance nbr s v
      have hcard : sp.scanned.card = s.scanned.card + 1 := Finset.card_insert_of_not_mem hn
      have hmax := Finset.card_le_univ sp.scanned
      have hlt : Fintype.card V - sp.scanned.card < fuel := by omega
      have ss' : sp.scanned ⊆ sp.seen := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Finset.mem_union_left _ hv
        · exact Finset.mem_union_left _ (ss hu)
      have hr' : root ∈ sp.seen := Finset.mem_union_left _ hr
      have hconn' : ∀ u ∈ sp.seen, Reach nbr root u := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu | hu
        · exact hconn u hu
        · exact Reach.step (hconn v hv) hu
      have hc' : ∀ u ∈ sp.scanned, nbr u ⊆ sp.seen := by
        intro u hu w hw
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Finset.mem_union_right _ hw
        · exact Finset.mem_union_left _ (hc u hu hw)
      obtain ⟨vs,t,ht,hteq,hrt,hnod,hfresh,hlen⟩ :=
        ih _ hlt sp rfl ss' hr' hconn' hc'
      have hnew : v ∉ vs := fun hh => hfresh v hh (Finset.mem_insert_self _ _)
      refine ⟨v::vs,t,Trace.cons hv hn ht,hteq,hrt,List.nodup_cons.mpr ⟨hnew,hnod⟩,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hn
        · exact fun hz => hfresh w hw (Finset.mem_insert_of_mem hz)
      · rw [List.length_cons,hlen,hcard]
        omega

theorem reachable_scan (nbr : V → Finset V) (root : V) :
    ∃ vs t, Trace nbr (initial root) vs t ∧ t.scanned = t.seen ∧
      (∀ v, v ∈ t.seen ↔ Reach nbr root v) ∧ vs.Nodup ∧
      vs.length ≤ Fintype.card V := by
  obtain ⟨vs,t,ht,hteq,hrt,hnod,_,hlen⟩ := finish nbr root (initial root)
    (by simp [initial]) (by simp [initial])
    (by intro v hv; have e : v = root := Finset.mem_singleton.mp hv; subst v; exact Reach.start)
    (by simp [initial])
  refine ⟨vs,t,ht,hteq,hrt,hnod,?_⟩
  have hh := Finset.card_le_univ t.scanned
  change _ = 0 + _ at hlen
  omega

end TIR3.CP14Traversal

#print axioms TIR3.CP14Traversal.reachable_scan
