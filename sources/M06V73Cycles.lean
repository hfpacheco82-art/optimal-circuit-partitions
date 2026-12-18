import M06V73Counting

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
namespace M06.V73
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) {r : V → ℝ} (D : OptimalData G r)

theorem cut_port_boundary (S : Finset V) (v : V) (e : E) (hv : v ∈ S)
    (hp : e ∈ ports G v) (he : e ∈ cut G S) (hmin : 2 ≤ subdegree G (inside G S) v) :
    subdegree G (inside G S) v = 2 := by
  have hc : (ports G v).card = 3 := G.cubic v
  rw [subdegree,cut_port_erase G S v e hv hp he hmin,Finset.card_erase_of_mem hp,hc]

theorem cut_at_degree_two (S : Finset V) (v : V) (hv : v ∈ S)
    (hd : subdegree G (inside G S) v = 2) :
    ∃ e ∈ ports G v, e ∈ cut G S := by
  have hp : (ports G v).card = 3 := G.cubic v
  have hsub : inside G S ∩ ports G v ⊆ ports G v := Finset.inter_subset_right
  have hnot : ¬ports G v ⊆ inside G S ∩ ports G v := by
    intro h
    have := Finset.card_le_card h
    change (inside G S ∩ ports G v).card = 2 at hd
    omega
  obtain ⟨e,he,hne⟩ := Finset.not_subset.mp hnot
  have hvE := (mem_ports G v e).mp he
  refine ⟨e,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  have h := Finset.card_le_card (Finset.inter_subset_right : S ∩ G.ends e ⊆ G.ends e)
  rw [G.loopless] at h
  have hpos : 0 < (S ∩ G.ends e).card := Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨hv,hvE⟩⟩
  by_contra ht
  have hh : (S ∩ G.ends e).card = 2 := by omega
  exact hne (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩,he⟩)

theorem inside_pair_card_le_one (v u : V) : (inside G {v,u}).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  have ends_eq (j : E) (hj : j ∈ inside G {v,u}) : G.ends j = ({v,u} : Finset V) := by
    apply Finset.eq_of_subset_of_card_le ((mem_inside_iff_endpoints G).mp hj)
    rw [G.loopless]
    by_cases h : v = u <;> simp [h]
  exact G.simple ((ends_eq e he).trans (ends_eq f hf).symm)

theorem degree_two_propagates (S T : Finset V) (v u : V)
    (huT : u ∈ T) (hT : eligible G T) (hST : S ∩ T = {v,u}) :
    subdegree G (inside G S) u ≤ 2 := by
  by_contra! h
  have hmax := subdegree_le_three G (inside G S) u
  have h3 : subdegree G (inside G S) u = 3 := by omega
  have hP : (ports G u).card = 3 := G.cubic u
  have ha : inside G S ∩ ports G u = ports G u :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hP]; exact h3.ge)
  have hc : inside G T ∩ ports G u ⊆ inside G (S ∩ T) := by
    intro e he
    have hp := (Finset.mem_inter.mp he).2
    have hh := (Finset.mem_inter.mp (ha.symm ▸ hp)).1
    rw [inside_inter]
    exact Finset.mem_inter.mpr ⟨hh,(Finset.mem_inter.mp he).1⟩
  have hle := Finset.card_le_card hc
  change subdegree G (inside G T) u ≤ (inside G (S ∩ T)).card at hle
  rw [hST] at hle
  have := hT.2.2 _ huT
  have := inside_pair_card_le_one G v u
  omega

/-- At order ten every tight support has degree two at every vertex.
The proof propagates the boundary condition along the connected support. -/
theorem every_support_two_regular_at_ten (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : Fintype.card V = 10) (hne : ¬ Canonical G D)
    (S : Finset V) (hS : S ∈ D.fam) (hSp : S ≠ Finset.univ) :
    ∀ v ∈ S, subdegree G (inside G S) v = 2 := by
  classical
  have h6 : 6 < Fintype.card V := by omega
  have hp := local_noncanonical_price G D hr cap total budget h6 hne
  have ht := (pointwise_bound_size_and_tight G r total hp).2 hn
  obtain ⟨_,v0,_,hcov⟩ := noncanonical_obstruction G D hr cap total budget h6 hne
  have ex (v : V) (i : Fin 3) : ∃ T : Finset V, eligible G T ∧ cost G r T = 6 ∧
        v ∈ T ∧ D.sels v i ∈ cut G T := by
    obtain ⟨T,hm,hpr,_,hv,hc⟩ := hcov v i
    exact ⟨T,(D.sat T hm hpr).1,(D.sat T hm hpr).2,hv,hc⟩
  obtain ⟨eS,cS⟩ := D.sat S hS hSp
  have hproper : S ⊂ (Finset.univ : Finset V) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hSp⟩
  have hcom : ((Finset.univ : Finset V) \ S).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => hSp (Finset.Subset.antisymm (Finset.subset_univ _) h))
  have hrS : (∑ v ∈ S, r v) < 1 := by
    have H := Finset.sum_sdiff (f := r) (Finset.subset_univ S)
    have H' := Finset.sum_pos (s := (Finset.univ : Finset V) \ S) (fun v _ => hr v) hcom
    linarith
  have hcut : (cut G S).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have h0 : (cut G S).card = 0 := by omega
    unfold cost at cS
    rw [h0,Nat.cast_zero,add_zero] at cS
    linarith
  obtain ⟨e,he⟩ := hcut
  have hx : (S ∩ G.ends e).card = 1 := (Finset.mem_filter.mp he).2
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hx
  have hx' : x ∈ S ∩ G.ends e := by simp [hx]
  obtain ⟨hxS,hxE⟩ := Finset.mem_inter.mp hx'
  have hdX := cut_port_boundary G S x e hxS ((mem_ports G x e).mpr hxE) he (eS.2.2 _ hxS)
  let A := S.filter (fun v => subdegree G (inside G S) v = 2)
  have hsub : A ⊆ S := Finset.filter_subset _ _
  have hnA : A.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hxS,hdX⟩⟩
  suffices hEq : A = S by
    intro v hv
    have ha : v ∈ A := hEq.symm ▸ hv
    exact (Finset.mem_filter.mp ha).2
  apply Classical.byContradiction
  intro hneq
  obtain ⟨f,hf,hc⟩ := eS.2.1 A hsub hnA hneq
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc
  have hv' : v ∈ A ∩ G.ends f := by simp [hv]
  obtain ⟨hvA,hvE⟩ := Finset.mem_inter.mp hv'
  obtain ⟨u,hun,huE⟩ := port_ends G v f ((mem_ports G v f).mpr hvE)
  have huE' : u ∈ G.ends f := by simp [huE]
  have huS := (mem_inside_iff_endpoints G).mp hf huE'
  have huA : u ∉ A := by
    intro hh
    have H := Finset.mem_inter.mpr ⟨hh,huE'⟩
    rw [hv,Finset.mem_singleton] at H
    exact hun H
  obtain ⟨hvS,hvd⟩ := Finset.mem_filter.mp hvA
  obtain ⟨g,hgP,hgC⟩ := cut_at_degree_two G S v hvS hvd
  obtain ⟨i,hi⟩ := D.ontoPort v _ hgP
  obtain ⟨j,hj⟩ := D.ontoPort v _ ((mem_ports G v f).mpr hvE)
  have hij : i ≠ j := by
    intro hh
    have hgf : g = f := hi.symm.trans (hh.symm ▸ hj)
    have h := (mem_inside_iff_endpoints G).mp (hgf.symm ▸ hf)
    have hh' : (S ∩ G.ends g).card = 1 := (Finset.mem_filter.mp hgC).2
    rw [Finset.inter_eq_right.mpr h,G.loopless] at hh'
    omega
  have hgi : D.sels v i ∈ cut G S := hi.symm ▸ hgC
  have hlocal : 2 * r v + (∑ e ∈ ports G v, ∑ u ∈ (G.ends e).erase v, r u) = 1 / 2 := ht v
  have exact_pair (T : Finset V) (W : V) (q : S ∩ T = {v,W}) (eq : G.ends f = {v,W})
      (et : eligible G T) : False := by
    have huW : u = W := by
      have hh := huE'
      rw [eq] at hh
      simpa [hun] using hh
    subst W
    have huT : u ∈ T := by
      have hh : u ∈ S ∩ T := by rw [q]; simp
      exact (Finset.mem_inter.mp hh).2
    have hle := degree_two_propagates G S T v u huT et q
    exact huA (Finset.mem_filter.mpr ⟨huS,by have := eS.2.2 _ huS; omega⟩)
  -- Complete the three exits, checking the six possibilities for the
  -- given exit and the internal port. Pair labels remain the graph edges.
  fin_cases i <;> fin_cases j
  all_goals try exact hij rfl
  · obtain ⟨A,eA,cA,vA,kA⟩ := ex v 2
    obtain ⟨B,eB,cB,vB,kB⟩ := ex v 1
    obtain ⟨a,b,c,pa,pb,pc,ab,ac,bc⟩ :=
      (of_three_cuts G D budget hr v A B S eA eB eS cA cB cS vA vB hvS kA kB hgi).2 hlocal
    exact exact_pair A b (by simpa [Finset.inter_comm] using ac) (hj ▸ pb) eA
  · obtain ⟨A,eA,cA,vA,kA⟩ := ex v 2
    obtain ⟨B,eB,cB,vB,kB⟩ := ex v 1
    obtain ⟨a,b,c,pa,pb,pc,ab,ac,bc⟩ :=
      (of_three_cuts G D budget hr v A B S eA eB eS cA cB cS vA vB hvS kA kB hgi).2 hlocal
    exact exact_pair B c (by simpa [Finset.inter_comm] using bc) (hj ▸ pc) eB
  · obtain ⟨A,eA,cA,vA,kA⟩ := ex v 2
    obtain ⟨C,eC,cC,vC,kC⟩ := ex v 0
    obtain ⟨a,b,c,pa,pb,pc,ab,ac,bc⟩ :=
      (of_three_cuts G D budget hr v A S C eA eS eC cA cS cC vA hvS vC kA hgi kC).2 hlocal
    exact exact_pair A a (by simpa [Finset.inter_comm] using ab) (hj ▸ pa) eA
  · obtain ⟨A,eA,cA,vA,kA⟩ := ex v 2
    obtain ⟨C,eC,cC,vC,kC⟩ := ex v 0
    obtain ⟨a,b,c,pa,pb,pc,ab,ac,bc⟩ :=
      (of_three_cuts G D budget hr v A S C eA eS eC cA cS cC vA hvS vC kA hgi kC).2 hlocal
    exact exact_pair C c bc (hj ▸ pc) eC
  · obtain ⟨B,eB,cB,vB,kB⟩ := ex v 1
    obtain ⟨C,eC,cC,vC,kC⟩ := ex v 0
    obtain ⟨a,b,c,pa,pb,pc,ab,ac,bc⟩ :=
      (of_three_cuts G D budget hr v S B C eS eB eC cS cB cC hvS vB vC hgi kB kC).2 hlocal
    exact exact_pair B a ab (hj ▸ pa) eB
  · obtain ⟨B,eB,cB,vB,kB⟩ := ex v 1
    obtain ⟨C,eC,cC,vC,kC⟩ := ex v 0
    obtain ⟨a,b,c,pa,pb,pc,ab,ac,bc⟩ :=
      (of_three_cuts G D budget hr v S B C eS eB eC cS cB cC hvS vB vC hgi kB kC).2 hlocal
    exact exact_pair C b ac (hj ▸ pb) eC

#print axioms M06.V73.every_support_two_regular_at_ten
end M06.V73
