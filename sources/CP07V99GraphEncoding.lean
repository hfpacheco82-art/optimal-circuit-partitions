import CP07V99AcceptEncoding

open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99
set_option linter.unusedSectionVars false

theorem mem_boundary_port {ps : List Group} (j : Fin ps.length) {v : Nat}
    (hv : v ∈ (ps.get j).ports) : (v,3+j.val) ∈ boundary 3 ps := by
  apply List.mem_flatMap.mpr
  refine ⟨(ps.get j,j.val),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.isLt),?_⟩
  exact List.mem_map.mpr ⟨v,hv,rfl⟩

theorem boundary_endpoints (ps : List Group) (e : Edge) (he : e ∈ boundary 3 ps) :
    e.1 < 3+ps.length ∧ e.2 < 3+ps.length := by
  obtain ⟨⟨g,i⟩,hi,he⟩ := List.mem_flatMap.mp he
  obtain ⟨v,hv,h⟩ := List.mem_map.mp he
  have hh := (List.mem_zipIdx hi).2.1
  subst e
  have h3 : v < 3 := by
    simp [Group.ports,List.mem_replicate] at hv
    omega
  simp at hh
  exact ⟨by omega, by omega⟩

theorem inner3_endpoints (m : Nat) (e : Edge) (he : e ∈ inner 3 m) :
    e.1 < 3 ∧ e.2 < 3 := by
  obtain ⟨⟨z,i⟩,hi,rfl⟩ := List.mem_map.mp he
  have hk := (List.mem_zipIdx (List.mem_filter.mp hi).1)
  have hz : z ∈ possibleEdges 3 := by
    rw [hk.2.2]
    exact List.getElem_mem (by omega)
  obtain ⟨p,hp,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  simp only [List.mem_range] at hp hq
  change q < 3 ∧ p < 3
  exact ⟨by omega, hp⟩

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem outside_distinct_no_edge (G : Network V E) (S : Finset V)
    {c d : Components G S} (hd : c ≠ d) :
    ¬ QuotientEdge G S (.inr c) (.inr d) := by
  rintro ⟨e,x,y,hx,hy,hqx,hqy⟩
  by_cases xs : x ∈ S
  · simp [quotientVertex,xs] at hqx
  by_cases ys : y ∈ S
  · simp [quotientVertex,ys] at hqy
  simp [quotientVertex,xs,ys] at hqx hqy
  exact hd (hqx.symm.trans ((Quot.sound ⟨e,hx,hy⟩).trans hqy))

theorem boundary_represents_edge (G : Network V E) (S : Finset V)
    (a : Fin 3 ≃ {v : V // v ∈ S}) {ps : List Group}
    (q : Fin ps.length ≃ Components G S)
    (hq : ∀ j, ps.get j = componentTriple G S a (q j)) (v : Fin 3) (j : Fin ps.length)
    (h : QuotientEdge G S (.inl (a v)) (.inr (q j))) :
    (v.val,3+j.val) ∈ boundary 3 ps := by
  obtain ⟨e,x,y,hx,hy,hqx,hqy⟩ := h
  have X := (quotientVertex_inl_iff G S).mp hqx
  subst x
  by_cases ys : y ∈ S
  · simp [quotientVertex,ys] at hqy
  simp [quotientVertex,ys] at hqy
  have hc : e ∈ componentCut G S (q j) := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_cut_of_split G S e ys (a v).property hy hx,
      ⟨y,(mem_componentVerts G S _ _).mpr ⟨ys,hqy⟩,hy⟩⟩
  have hC : 0 < (componentPorts G S (q j) (a v).val).card :=
    Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr ⟨(mem_ports _ _ _).mpr hx,hc⟩⟩
  apply mem_boundary_port j
  rw [hq]
  fin_cases v <;> simp [componentTriple, Group.ports,List.mem_replicate]
  all_goals intro H; have hh : (componentPorts G S (q j) _).card ≠ 0 := Nat.ne_of_gt hC; exact hh (congrArg Finset.card H)

theorem quotient_symm (G : Network V E) (S : Finset V) {u v : QuotientVertex G S} :
    QuotientEdge G S u v → QuotientEdge G S v u := by
  rintro ⟨e,x,y,hx,hy,hu,hv⟩
  exact ⟨e,y,x,hy,hx,hv,hu⟩

/-- All physically induced exterior components pass the executable
connectivity test. Only the internal edge pattern and its degree census
are input to this transport theorem. -/
theorem physical_models_of_internal (G : Network V E) (S : Finset V)
    (conn : DeleteConnected G) (a : Fin 3 ≃ {v : V // v ∈ S})
    (m : Nat) (hm : m < 2 ^ (possibleEdges 3).length)
    (hi : ∀ u v : Fin 3, u ≠ v → QuotientEdge G S (.inl (a u)) (.inl (a v)) →
        (u.val,v.val) ∈ inner 3 m ∨ (v.val,u.val) ∈ inner 3 m)
    (hc : vacant 3 (inner 3 m) =
          (3 - (internalPorts G S (a 0).val).card,
           3 - (internalPorts G S (a 1).val).card,
           3 - (internalPorts G S (a 2).val).card)) :
    ∃ ps : List Group, ∃ q : Fin ps.length ≃ Components G S,
      (∀ j, ps.get j = componentTriple G S a (q j)) ∧ (inner 3 m,ps) ∈ models 3 := by
  obtain ⟨ps,q,hq,hout⟩ := physical_component_serialization G S conn a
  refine ⟨ps,q,hq,models_membership m hm rfl (hc ▸ hout) ?_⟩
  let e : Fin (3+ps.length) ≃ QuotientVertex G S := finSumFinEquiv.symm.trans (Equiv.sumCongr a q)
  have eL (d : Fin 3) : e (d.castAdd ps.length) = Sum.inl (a d) := by
    change Equiv.sumCongr a q (finSumFinEquiv.symm (d.castAdd ps.length)) = _
    rw [show d.castAdd ps.length = finSumFinEquiv (Sum.inl d) from rfl,Equiv.symm_apply_apply]
    rfl
  have eR (j : Fin ps.length) : e (Fin.natAdd 3 j) = Sum.inr (q j) := by
    change Equiv.sumCongr a q (finSumFinEquiv.symm (Fin.natAdd 3 j)) = _
    rw [show Fin.natAdd 3 j = finSumFinEquiv (Sum.inr j) from rfl,Equiv.symm_apply_apply]
    rfl
  apply accepts_three_of_delete_cuts
  · intro j hj
    obtain h|h := List.mem_append.mp hj
    · have hJ := inner3_endpoints m j h
      exact ⟨by omega,by omega⟩
    · exact boundary_endpoints ps j h
  · intro d hd
    let o : Fin 3 := ⟨d,hd⟩
    apply serial_delete_cut G S conn e (o.castAdd ps.length) (a o) (eL o)
    intro u v huv hv
    revert huv hv
    refine Fin.addCases (fun x => ?_) (fun x => ?_) u
    · refine Fin.addCases (fun y => ?_) (fun j => ?_) v
      · intro h hE
        rw [eL,eL] at hE
        exact (hi x y (fun hh => h (congrArg (Fin.castAdd ps.length) hh)) hE).imp
          (List.mem_append_left _) (List.mem_append_left _)
      · intro _ hE
        rw [eL,eR] at hE
        exact Or.inl (List.mem_append_right _ (boundary_represents_edge G S a q hq x j hE))
    · refine Fin.addCases (fun y => ?_) (fun j => ?_) v
      · intro _ hE
        rw [eR,eL] at hE
        exact Or.inr (List.mem_append_right _ (boundary_represents_edge G S a q hq y x (quotient_symm G S hE)))
      · intro h hE
        rw [eR,eR] at hE
        exact (outside_distinct_no_edge G S
          (fun hh => h (congrArg (Fin.natAdd 3) (q.injective hh))) hE).elim

#print axioms physical_models_of_internal
end TIR2.CP07.V99
