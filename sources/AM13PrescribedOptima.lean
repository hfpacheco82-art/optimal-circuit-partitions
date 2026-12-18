import AM13SelectedFamily

open TIR2.V57.Geometry TIR2.V88.Separators TIR2.V80 TIR2.M08.V88 TIR2.CP07.V99.AM11
open TIR2.V87.AM13 TIR2.Amigo05.V70 TIR2.AM11.V97 TIR2.V87.NetworkOpening CP07V97.AM11
open scoped BigOperators symmDiff
open Classical

namespace TIR2.AM13.Tree
noncomputable section

/-- The prescribed tree assembly itself contains its genuine canonical
and all-split literal LP optima. Their exact metric and spectrum use every
occurrence mask. The source certificate standard_tree_witness also
gives the exact labelled quotient and the retained overlap rank. -/
theorem prescribed_tree_optima {J : Type*} [Fintype J] [DecidableEq J]
    (T : SimpleGraph J) [Fintype T.edgeSet] (ht : T.IsTree)
    (hm : 0 < Fintype.card T.edgeSet)
    (pos : ∀ j, 0 < Fintype.card (Inc T j)) (l : Leaf T) :
    let m := Fintype.card T.edgeSet
    let R := assemblyGraph T pos
    let G := graphNetwork R (assembly_cubic T pos)
    let s : PV T := .inr (l,1)
    let t : PV T := .inr (l,2)
    let q : R.edgeSet := ⟨s(s,t),(SimpleGraph.mem_edgeSet R).mpr (assembly_opening T pos l)⟩
    Fintype.card (PV T) = 2*m+4*Fintype.card (Leaf T) ∧
    ∃ (L : Labelling G) (P Q : CP07V98.Partition (PV T × Fin 4)),
      IsOpenOptimum L q s t P ∧ IsOpenOptimum L q s t Q ∧
      P.closed = Finset.univ.image (fun v : PV T => points (TMask v)) ∧
      CP07V98.radius P Q = (2 * m : ℝ) ∧
      (∀ z : ℤ, (∃ H : Finset (PV T × Fin 4), P.count H - Q.count H = (z : ℝ)) ↔
        -(2 * (m : ℤ)) ≤ z ∧ z ≤ 2 * (m : ℤ)) := by
  intro m R G s t q
  have he : G.ends q = {s,t} := physicalEnds_pair R q rfl
  have hst : s ≠ t := R.ne_of_adj (assembly_opening T pos l)
  have hs : Adjacent G s t := ⟨hst,q,he⟩
  have bc : Biconn (Adjacent G) :=
    graphNetwork_biconn R (assembly_cubic T pos) (glued_biconn (assembly T pos) ht.isConnected)
  have hb (e : T.edgeSet) : T.IsBridge e.val :=
    (SimpleGraph.isAcyclic_iff_forall_edge_isBridge.mp ht.IsAcyclic) e.property
  let M := networkSplit R (assembly_cubic T pos) (assemblySpec T pos hb)
  have ho : ∀ i, ¬ Ends (M:=M) s t i := opening_unmarked T pos l hb
  obtain ⟨ell,_,_⟩ := exists_bipolar_open_full hst he bc
  let N := numbering ell
  let L := labels M netSym (cubic_numbering N) bc
  obtain ⟨x,y,hx,hy,hxy,_,hrad,_,_,hspec,_⟩ :=
    geometry_of_opening M L N netSym netIrr (cubic_numbering N) bc hs ho
  let P := physicalPartition M L N netSym netIrr (cubic_numbering N) bc hs ho x
  have C : Fintype.card (PV T) = 2*m+4*Fintype.card (Leaf T) := assembly_card T
  have E : (∅ : Finset T.edgeSet) ∆ Finset.univ = Finset.univ := bot_symmDiff _
  have Hcard : (Finset.univ : Finset T.edgeSet).card = m := Finset.card_univ
  refine ⟨C,numberedLabelling N,P ∅,P Finset.univ,
    physicalPartition_optimum N M L hst he bc ho x y hx hy hxy ∅,
    physicalPartition_optimum N M L hst he bc ho x y hx hy hxy Finset.univ,
    empty_is_canonical M L N netSym netIrr (cubic_numbering N) bc hs ho x,?_,?_⟩
  · have h := hrad ∅ Finset.univ
    rw [E,Hcard] at h
    exact h
  · intro z
    have H := hspec ∅ Finset.univ z
    have r : rootSeam M L x ∅ Finset.univ := by
      apply (root_seam_iff M L netSym netIrr (cubic_numbering N) bc hs ho x ∅ Finset.univ).mpr
      have ht (x : T.edgeSet → Bool) : trim ∅ x = fun _ => false := by funext i; simp [trim]
      have F : (Finset.univ : Finset T.edgeSet).filter (fun _ => True) = Finset.univ := by ext; simp
      simp only [regionNumber,Finset.empty_inter,E,seamRegion,ht,eq_self,F,Hcard]
      exact hm
    simp only [r, if_true, E, Hcard, TIR2.CP07.V96.I] at H
    exact H

#print axioms prescribed_tree_optima
end
end TIR2.AM13.Tree
