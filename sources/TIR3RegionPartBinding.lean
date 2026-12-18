import TIR3ArticleRegional
import AM13Geometry

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree
open TIR3.RegionConnectivity TIR3.RegionRestriction TIR3.RegionBoundary
open TIR2.CP07.V96

namespace TIR3.MetricMoments
noncomputable section
open Classical
set_option maxHeartbeats 1500000

variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)

def cutBool (A : Finset J) (i : J) : Bool := if i ∈ A then true else false

theorem cell_reach_cut_iff (A : Finset J) (c d : Cells S) :
    Relation.ReflTransGen (openLinks (treeEdge M S) {i | cutBool A i = true}) c d ↔
      Relation.ReflTransGen (CutLink M S A) c.val d.val := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨i,hi,he⟩ := he
      exact ih.tail ⟨i,by simpa [cutBool] using hi,he⟩
  · intro h
    have lift {b : J → Bool} (p : Relation.ReflTransGen (CutLink M S A) c.val b) :
        ∀ hb : b ∈ Finset.univ.image (fun x : Copy S => x.bits), Relation.ReflTransGen (openLinks (treeEdge M S)
          {i | cutBool A i = true}) c ⟨b,hb⟩ := by
      induction p with
      | refl =>
        intro h
        have he : c = ⟨c.val,h⟩ := rfl
        rw [← he]
      | @tail a b hab step ih =>
        intro hb
        obtain ⟨i,hi,x,y,hx,hy,he⟩ := step
        have ha : a ∈ Finset.univ.image (fun x : Copy S => x.bits) := hx ▸ Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
        exact (ih ha).tail ⟨i,by simpa [cutBool] using hi,⟨x,y,hx,hy,he⟩⟩
    exact lift h d.property

theorem component_is_partition_fibre (A : Finset J) {s t : V} (hs : Adjacent G s t)
    (ho : ∀ i, ¬ Ends (M := M) s t i) (bc : Biconn (Adjacent G))
    (cub : Cubic (Adjacent G)) (x : Copy S) :
    regionComponent M S (fibreRegion M S (fun i => i ∈ A) (fun i => x.bits i)) (cell M S x) (cutBool A) := by
  intro d
  rw [cell_reach_cut_iff]
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp d.property
  change (∀ i : {i // i ∈ A}, d.val i = x.bits i) ↔ Relation.ReflTransGen (CutLink M S A) x.bits d.val
  rw [← hy, quotient_cut_iff M S (netSym (G := G)) (netIrr (G := G))
    cub bc hs ho,trim_eq_iff]
  change (∀ i : {i // i ∈ A}, y.bits i = x.bits i) ↔ _
  exact ⟨fun h i hi => (h ⟨i,hi⟩).symm,fun h i => (h i i.property).symm⟩

#print axioms cell_reach_cut_iff
#print axioms component_is_partition_fibre
end
end TIR3.MetricMoments
