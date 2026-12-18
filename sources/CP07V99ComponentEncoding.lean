import CP07V99Sorted

open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99

/-- Sorting by multiplicity is not a quotient of the components: equal
triples remain separately indexed. Lift a permutation of labels back
to a permutation of their occurrences, allowing repeated labels. -/
theorem lift_label_perm {α β : Type*} (f : α → β) {a b : List β}
    (h : a.Perm b) {l : List α} (hl : l.map f = a) :
    ∃ r : List α, r.Perm l ∧ r.map f = b := by
  induction h generalizing l with
  | nil => exact ⟨l,List.Perm.refl _,hl⟩
  | cons x _ ih =>
    cases l with
    | nil => simp at hl
    | cons u us =>
      simp only [List.map_cons,List.cons.injEq] at hl
      obtain ⟨r,hr,hrm⟩ := ih hl.2
      exact ⟨u::r,hr.cons _,by simp [hl.1,hrm]⟩
  | swap x y xs =>
    rcases l with _|⟨u,_|⟨v,us⟩⟩ <;> simp only [List.map_cons,List.map_nil,
      List.cons.injEq, and_false] at hl
    · simp at hl
    · simp at hl
    · exact ⟨v::u::us,List.Perm.swap u v us,by simp [hl.1,hl.2.1,hl.2.2]⟩
  | trans _ _ i j =>
    obtain ⟨r,hr,hf⟩ := i hl
    obtain ⟨s,hs,hg⟩ := j hf
    exact ⟨s,hs.trans hr,hg⟩

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (S : Finset V)

theorem physical_component_serialization (conn : DeleteConnected G)
    (a : Fin 3 ≃ {v : V // v ∈ S}) :
    ∃ ps : List Group, ∃ q : Fin ps.length ≃ Components G S,
      (∀ j, ps.get j = componentTriple G S a (q j)) ∧
      ps ∈ outside 9
        (3 - (internalPorts G S (a 0).val).card,
         3 - (internalPorts G S (a 1).val).card,
         3 - (internalPorts G S (a 2).val).card) groups := by
  classical
  have hs : S.card = 3 := by
    simpa using (Fintype.card_congr a).symm
  obtain ⟨ps,ho,hp,hc⟩ := physicalTriples_serialOrder G S conn a
  let f := componentTriple G S a
  let l := (Finset.univ : Finset (Components G S)).toList
  have hp' : (l.map f).Perm ps := hp.symm
  obtain ⟨r,hr,hm⟩ := lift_label_perm f hp' (rfl : l.map f = l.map f)
  have hl : ps.length = r.length := by simpa using (congrArg List.length hm).symm
  have hj : Function.Bijective r.get := by
    constructor
    · exact List.nodup_iff_injective_get.mp (hr.nodup_iff.mpr (Finset.nodup_toList _))
    · intro x
      apply List.mem_iff_get.mp
      exact hr.mem_iff.mpr (by simp [l])
  let q := (finCongr hl).trans (Equiv.ofBijective r.get hj)
  refine ⟨ps,q,?_,?_⟩
  · intro j
    subst ps
    simp [q,List.get_eq_getElem,f]
  · rw [← hc]
    apply outside_complete ho
    · have h := component_count_bound G S conn (by omega)
      have hh : r.length = Fintype.card (Components G S) := by simpa [l] using hr.length_eq
      omega
    · intro g hg
      have hh := physicalTriples_supported G S conn a g (hp.mem_iff.mp hg)
      rw [mem_groups_iff] at hh
      unfold Group.total positiveCoordinates at *
      obtain ⟨x,y,z⟩ := g
      simp only at *
      split at hh <;> split at hh <;> split at hh <;> omega

#print axioms physical_component_serialization
end TIR2.CP07.V99
