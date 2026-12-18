import M08V88BuildRead

namespace TIR2.V88.Separators

open TIR2.V57.Geometry TIR2.Amigo05.V70
variable {V I : Type*}
variable {adj : V → V → Prop}

/-- Flipping an edge orientation does not change the separator property. -/
theorem splitEdge_symm (sym : Symmetric adj) {u v : V} (h : SplitEdge adj u v) :
    SplitEdge adj v u := by
  refine ⟨sym h.1,fun hc => h.2 ?_⟩
  intro x y hx hy
  exact link_mono adj (fun _ hz => ⟨hz.2,hz.1⟩) (hc x y ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩)

/-- Thus an arbitrary set of distinct unoriented edges of J, with any
chosen orientations, automatically satisfies the disjoint-endpoint spec. -/
def splitSpecOfSet (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) (u v : I → V)
    (he : ∀ i, SplitEdge adj (u i) (v i))
    (inj : ∀ i j, (u i = u j ∧ v i = v j) ∨ (u i = v j ∧ v i = u j) → i = j) :
    SplitSpec (I := I) adj :=
  { left := u
    right := v
    distinct := by
      intro i eq
      exact irrefl (u i) (by simpa only [← eq] using (he i).1)
    edge := he
    disjoint := by
      intro i j x hi hj
      rcases hi with rfl|rfl <;> rcases hj with hj|hj
      · exact inj i j (.inl
          ⟨hj,split_edge_matching adj sym irrefl cub bc (he i) (hj.symm ▸ he j)⟩)
      · exact inj i j (.inr
          ⟨hj,split_edge_matching adj sym irrefl cub bc (he i) (hj.symm ▸ splitEdge_symm sym (he j))⟩)
      · exact inj i j (.inr
          ⟨split_edge_matching adj sym irrefl cub bc (splitEdge_symm sym (he i)) (hj.symm ▸ he j),hj⟩)
      · exact inj i j (.inl
          ⟨split_edge_matching adj sym irrefl cub bc (splitEdge_symm sym (he i))
            (hj.symm ▸ splitEdge_symm sym (he j)),hj⟩) }

/-- Any choice of three different port numbers listing the neighbours is
valid; there is no assumption about a favorable local ordering. -/
noncomputable def numberingOfCubic (hc : Cubic adj) : Numbering (adj := adj) := by
  classical
  choose x y z hxy hxz hyz h using hc
  let nbr (v : V) (j : Fin 3) := ![x v,y v,z v] j
  refine ⟨nbr,?_ ,?_⟩
  · intro v j k he
    fin_cases j <;> fin_cases k <;> simp_all [nbr,hxy,hxz,hyz,
      Ne.symm (hxy v),Ne.symm (hxz v),Ne.symm (hyz v)]
  · intro v w
    rw [h]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp [nbr]

section Finite
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Simultaneous construction of all masks from any selected family,
including the empty selection, with exact occurrence partition and all
flag counts. The split labels and graph are constructed, not assumed. -/
theorem simultaneous_partition (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) (u v : I → V)
    (he : ∀ i, SplitEdge adj (u i) (v i))
    (inj : ∀ i j, (u i = u j ∧ v i = v j) ∨ (u i = v j ∧ v i = u j) → i = j)
    (N : Numbering (adj := adj)) {s t : V} (hs : adj s t)
    (hn : ∀ i, ¬ ((s = u i ∧ t = v i) ∨ (s = v i ∧ t = u i))) :
    let M := splitSpecOfSet sym irrefl cub bc u v he inj
    ∃ L : SideLabels M,
     (∀ c : AllIndex L, MinimalOpen N (Enabled s t) (allColumn N sym c)) ∧
     (∀ w j, ∃! c : AllIndex L, hasPoint (allColumn N sym c w) j = true) ∧
     Fintype.card (AllIndex L) = Fintype.card V + 1 ∧
     ∀ w j, (Finset.univ.filter (fun c : AllIndex L => flagAt (allColumn N sym c w) j)).card =
       (if ∃ i, (w = u i ∧ N.nbr w j = v i) ∨ (w = v i ∧ N.nbr w j = u i) then 3 else 1) := by
  classical
  intro M
  let L : SideLabels M := labels M sym cub bc
  change (∀ i, ¬ Ends (M := M) s t i) at hn
  refine ⟨L,allColumn_minimal_after_open N sym irrefl cub bc hs hn,allColumn_cover N sym irrefl,
    num_columns_after_open sym irrefl cub bc hs hn,?_⟩
  intro w j
  by_cases h : ∃ i, Ends (M := M) w (N.nbr w j) i
  · have hh : ∃ i, (w = u i ∧ N.nbr w j = v i) ∨ (w = v i ∧ N.nbr w j = u i) := h
    rw [if_pos hh]
    obtain ⟨i,hi⟩ := h
    exact read_count_when_selected N sym irrefl w j i hi
  · have hh : ¬ ∃ i, (w = u i ∧ N.nbr w j = v i) ∨ (w = v i ∧ N.nbr w j = u i) := h
    rw [if_neg hh]
    push_neg at h
    exact read_count_when_unselected N sym irrefl w j h
end Finite

#print axioms splitSpecOfSet
#print axioms simultaneous_partition
end TIR2.V88.Separators
