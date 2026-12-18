import M08V88GraphSplit
import Mathlib.Combinatorics.SimpleGraph.Path

namespace TIR2.AM11.V97
open TIR2.V88.Separators
local notation "Reach" => Relation.ReflTransGen

variable {J V : Type*} (T : SimpleGraph J)

/-- A collection of local graphs glued along two-point interfaces indexed by
the edges of T. No global connectedness or separator assumptions occur. -/
structure Cells where
  owns : J → V → Prop
  localAdj : J → V → V → Prop
  local_symm : ∀ j, Symmetric (localAdj j)
  local_irrefl : ∀ j, Irreflexive (localAdj j)
  local_owns : ∀ j x y, localAdj j x y → owns j x ∧ owns j y
  covers : ∀ x, ∃ j, owns j x
  survivor : ∀ j d x y, owns j x → owns j y → x ≠ d → y ≠ d →
    Reach (Link (localAdj j) (fun u => u ≠ d)) x y
  interface : T.edgeSet → Bool → V
  interface_inj : Function.Injective (Function.uncurry interface)
  interface_owns : ∀ (e : T.edgeSet) b j, j ∈ (e : Sym2 J) → owns j (interface e b)
  shared : ∀ j k x, j ≠ k → owns j x → owns k x →
    ∃ (e : T.edgeSet) (b : Bool), (e : Sym2 J) = s(j,k) ∧ x = interface e b
  interface_side : ∀ e : T.edgeSet, ∀ b j, owns j (interface e b) → j ∈ (e : Sym2 J)
  interface_edge : ∀ e : T.edgeSet, ∃ j, localAdj j (interface e false) (interface e true)
  third_vertex : ∀ (e : T.edgeSet) j, j ∈ (e : Sym2 J) →
    ∃ x, owns j x ∧ x ≠ interface e false ∧ x ≠ interface e true

variable {T} (P : Cells (V := V) T)

def glued (x y : V) : Prop := ∃ j, P.localAdj j x y

theorem glued_symm : Symmetric (glued P) := by
  rintro x y ⟨j,h⟩
  exact ⟨j,P.local_symm j h⟩

theorem glued_irrefl : Irreflexive (glued P) := by
  rintro x ⟨j,h⟩
  exact P.local_irrefl j x h

theorem local_to_glued {j : J} {Q : V → Prop} {x y : V}
    (h : Reach (Link (P.localAdj j) Q) x y) :
    Reach (Link (glued P) Q) x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail ⟨he.1,he.2.1,j,he.2.2⟩

theorem pair_survives (d : V) {j k : J} (h : T.Adj j k) :
    ∃ y, y ≠ d ∧ P.owns j y ∧ P.owns k y := by
  let e : T.edgeSet := ⟨s(j,k),h⟩
  have h₀ (b : Bool) : P.owns j (P.interface e b) := P.interface_owns e b j (Sym2.mem_mk_left _ _)
  have h₁ (b : Bool) : P.owns k (P.interface e b) := P.interface_owns e b k (Sym2.mem_mk_right _ _)
  by_cases he : P.interface e false = d
  · have hn : P.interface e true ≠ d := by
      intro hg
      have hh : (e,true) = (e,false) := P.interface_inj (hg.trans he.symm)
      exact Bool.noConfusion (congrArg Prod.snd hh)
    exact ⟨_,hn,h₀ true,h₁ true⟩
  · exact ⟨_,he,h₀ false,h₁ false⟩

theorem glued_biconn (hT : T.Connected) :
    Biconn (glued P) := by
  intro d x y hx hy
  obtain ⟨j,hjx⟩ := P.covers x
  obtain ⟨k,hky⟩ := P.covers y
  obtain ⟨w⟩ := hT j k
  have wlift {a b} (w : T.Walk a b) :
      ∀ p q, P.owns a p → P.owns b q → p ≠ d → q ≠ d →
        Reach (Link (glued P) (fun u => u ≠ d)) p q := by
    induction w with
    | nil =>
      intro p q hp hq hpd hqd
      exact local_to_glued P (P.survivor _ d p q hp hq hpd hqd)
    | cons h _ ih =>
      intro p q hp hq hpd hqd
      obtain ⟨z,hzd,ha,hb⟩ := pair_survives P d h
      exact (local_to_glued P (P.survivor _ d p z hp ha hpd hzd)).trans
        (ih z q hb hq hzd hqd)
  exact wlift w x y hjx hky hx hy

/-- Deleting both physical endpoints of a bridge of the gluing graph
separates the two corresponding sides in the physical graph. -/
theorem glued_split (e : T.edgeSet) (hbr : T.IsBridge e.val) :
    SplitEdge (glued P) (P.interface e false) (P.interface e true) := by
  classical
  refine ⟨P.interface_edge e,?_⟩
  have hE : ∃ a b, e.val = s(a,b) := Sym2.ind (fun u v => ⟨u,v,rfl⟩) e.val
  obtain ⟨a,b,he⟩ := hE
  let U := SDiff.sdiff T (SimpleGraph.fromEdgeSet ({e.val} : Set (Sym2 J)))
  have no_ab : ¬ U.Reachable a b := by
    unfold U
    rw [he]
    rw [he] at hbr
    exact (SimpleGraph.isBridge_iff.mp hbr).2
  let D := DeleteTwo (P.interface e false) (P.interface e true)
  have same {j k x} (hx : D x) (h₁ : P.owns j x) (h₂ : P.owns k x) : U.Reachable j k := by
    by_cases hjk : j = k
    · subst k
      exact SimpleGraph.Reachable.rfl
    · obtain ⟨f,c,hf,hx'⟩ := P.shared j k x hjk h₁ h₂
      have hfe : f.val ≠ e.val := by
        intro he
        have h := Subtype.ext he
        subst f
        rw [hx'] at hx
        cases c
        · exact hx.1 rfl
        · exact hx.2 rfl
      have H : T.Adj j k := by
        have ht := f.property
        rwa [hf] at ht
      apply SimpleGraph.Adj.reachable
      change (SDiff.sdiff T (SimpleGraph.fromEdgeSet ({e.val} : Set (Sym2 J)))).Adj j k
      rw [SimpleGraph.sdiff_adj,SimpleGraph.fromEdgeSet_adj]
      exact ⟨H,fun hm => hfe (hf.trans (Set.mem_singleton_iff.mp hm.1))⟩
  have step {x y} (h : Reach (Link (glued P) D) x y)
      (hx : D x) (hy : D y) :
      ∀ j k, P.owns j x → P.owns k y → U.Reachable j k := by
    induction h with
    | refl => exact fun _ _ h₁ h₂ => same hx h₁ h₂
    | tail _ e ih =>
      intro j k hj hk
      obtain ⟨l,hl⟩ := e.2.2
      have ow := P.local_owns _ _ _ hl
      exact (ih e.1 j l hj ow.1).trans (same e.2.1 ow.2 hk)
  obtain ⟨x,hx,hx₀,hx₁⟩ := P.third_vertex e a (by rw [he]; exact Sym2.mem_mk_left _ _)
  obtain ⟨y,hy,hy₀,hy₁⟩ := P.third_vertex e b (by rw [he]; exact Sym2.mem_mk_right _ _)
  intro hconn
  exact no_ab (step (hconn x y ⟨hx₀,hx₁⟩ ⟨hy₀,hy₁⟩) ⟨hx₀,hx₁⟩ ⟨hy₀,hy₁⟩ _ _ hx hy)

def gluedSplitSpec (hbr : ∀ e : T.edgeSet, T.IsBridge e.val) :
    SplitSpec (I := T.edgeSet) (glued P) where
  left e := P.interface e false
  right e := P.interface e true
  distinct e h := Bool.noConfusion (congrArg Prod.snd (@P.interface_inj (e,false) (e,true) h))
  edge e := glued_split P e (hbr e)
  disjoint := by
    intro e f x h1 h2
    have H (b c : Bool) (h : P.interface e b = P.interface f c) : e = f :=
      congrArg Prod.fst (@P.interface_inj (e,b) (f,c) h)
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact H false false (h1.symm.trans h2)
    · exact H false true (h1.symm.trans h2)
    · exact H true false (h1.symm.trans h2)
    · exact H true true (h1.symm.trans h2)

#print axioms glued_biconn
#print axioms gluedSplitSpec
end TIR2.AM11.V97
