import TIR3ArticleMoments
import TIR3RegionBoundary

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree
open TIR3.RegionConnectivity TIR3.RegionRestriction TIR3.RegionBoundary

namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1300000
variable {A I : Type*}

def openLinks (edge : I → A → A → Prop) (cuts : Set I) (x y : A) : Prop :=
  ∃ i, i ∉ cuts ∧ edge i x y

def adjacentLinks (edge : I → A → A → Prop) (x y : A) : Prop := ∃ i, edge i x y

def isInternal (edge : I → A → A → Prop) (R : A → Prop) (i : I) : Prop :=
  ∃ x y, edge i x y ∧ R x ∧ R y

def isBoundary (edge : I → A → A → Prop) (R : A → Prop) (i : I) : Prop :=
  ∃ x y, edge i x y ∧ ¬(R x ↔ R y)

theorem component_region_iff (edge : I → A → A → Prop)
    (sym : ∀ i x y, edge i x y → edge i y x)
    (bridge : ∀ i x y, edge i x y → ¬ Relation.ReflTransGen (openLinks edge {i}) x y)
    (R : A → Prop) (c : A) (hc : R c)
    (conn : ∀ x y, R x → R y → Relation.ReflTransGen (fun a b => R a ∧ R b ∧ adjacentLinks edge a b) x y)
    (cuts : Set I) :
    (∀ d, R d ↔ Relation.ReflTransGen (openLinks edge cuts) c d) ↔
      (∀ i, isInternal edge R i → i ∉ cuts) ∧ (∀ i, isBoundary edge R i → i ∈ cuts) := by
  have hsym : ∀ {x y}, openLinks edge cuts x y → openLinks edge cuts y x := by
    rintro x y ⟨i,hi,h⟩
    exact ⟨i,hi,sym i x y h⟩
  have rev {a b : A} (p : Relation.ReflTransGen (openLinks edge cuts) a b) :
      Relation.ReflTransGen (openLinks edge cuts) b a := by
    induction p with
    | refl => exact .refl
    | tail _ he ih => exact (Relation.ReflTransGen.single (hsym he)).trans ih
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · rintro i ⟨x,y,hxy,hx,hy⟩ hi
      have p : Relation.ReflTransGen (openLinks edge cuts) x y :=
        (rev ((h x).1 hx)).trans ((h y).1 hy)
      apply bridge i x y hxy
      apply p.mono
      rintro a b ⟨j,hj,he⟩
      exact ⟨j,fun e => hj ((Set.mem_singleton_iff.mp e).symm ▸ hi),he⟩
    · rintro i ⟨x,y,hxy,hR⟩
      apply Classical.byContradiction
      intro hi
      apply hR
      exact ⟨fun hx => (h y).2 (((h x).1 hx).tail ⟨i,hi,hxy⟩),
        fun hy => (h x).2 (((h y).1 hy).tail ⟨i,hi,sym i x y hxy⟩)⟩
  · rintro ⟨hi,hb⟩ d
    constructor
    · intro hd
      apply (conn c d hc hd).mono
      rintro x y ⟨hx,hy,i,he⟩
      exact ⟨i,hi i ⟨x,y,he,hx,hy⟩,he⟩
    · intro h
      induction h with
      | refl => exact hc
      | tail _ hxy hx =>
        obtain ⟨i,hin,he⟩ := hxy
        apply Classical.byContradiction
        intro hnot
        exact hin (hb i ⟨_,_,he,fun hh => hnot (hh.mp hx)⟩)

section Actual
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)

abbrev treeEdge (i : J) (a b : Cells S) : Prop := quotientAdj S i a.val b.val

theorem physical_tree_region (R : Cells S → Prop) (c : Cells S) (hc : R c)
    (conn : Conn (cellGraph S).Adj R) (cuts : Set J) :
    (∀ d, R d ↔ Relation.ReflTransGen (openLinks (treeEdge M S) cuts) c d) ↔
      (∀ i, isInternal (treeEdge M S) R i → i ∉ cuts) ∧
      (∀ i, boundary M S R i → i ∈ cuts) := by
  apply component_region_iff _ _ _ R c hc _ cuts
  · rintro i a b ⟨x,y,hx,hy,hxy⟩
    exact ⟨y,x,hy,hx, hxy.2.1,hxy.1,Ne.symm hxy.2.2⟩
  · intro i a b
    have preserve {a b : Cells S} (path : Relation.ReflTransGen (openLinks (treeEdge M S) {i}) a b) :
        a.val i = b.val i := by
      induction path with
      | refl => rfl
      | tail _ hstep hp =>
        obtain ⟨j,hj,u,v,hu,hv,huv⟩ := hstep
        have ne : i ≠ j := fun h => hj (Set.mem_singleton_iff.mpr h.symm)
        exact hp.trans ((congrFun hu i).symm.trans ((aux_other_bits S ne huv).trans (congrFun hv i)))
    rintro ⟨x,y,hx,hy,hxy⟩ path
    apply hxy.2.2
    exact (congrFun hx i).trans ((preserve path).trans (congrFun hy i).symm)
  · intro a b ha hb
    exact (conn a b ha hb).mono fun p q h => h
end Actual

#print axioms component_region_iff
#print axioms physical_tree_region
end
end TIR3.MetricMoments
