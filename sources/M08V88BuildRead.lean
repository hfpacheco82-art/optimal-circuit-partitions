import M08V88BuildOpening

namespace TIR2.V88.Separators

open TIR2.V57.Geometry TIR2.Amigo05.V70
variable {V I : Type*}
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} {L : SideLabels M}
variable (N : Numbering (adj := adj))

theorem both_endpoint_is_selected (irrefl : Irreflexive adj) {u v : V} (huv : adj u v)
    (i : I) (hu : Endpoint M i u) (hv : Endpoint M i v) : Ends (M := M) u v i := by
  have ne : u ≠ v := fun h => irrefl u (by simpa only [← h] using huv)
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact (ne (hu.trans hv.symm)).elim
  · exact .inl ⟨hu,hv⟩
  · exact .inr ⟨hu,hv⟩
  · exact (ne (hu.trans hv.symm)).elim

theorem edge_bit_unique (irrefl : Irreflexive adj) {u v : V} (huv : adj u v)
    (ns : ∀ i, ¬ Ends (M := M) u v i) {x y x' y' : Copy L}
    (hx : x.orig = u) (hy : y.orig = v)
    (hx' : x'.orig = u) (hy' : y'.orig = v)
    (hb : x.bits = y.bits) (hb' : x'.bits = y'.bits) :
    x.bits = x'.bits := by
  classical
  funext i
  by_cases hu : Endpoint M i u
  · have hn : ¬ Endpoint M i v := fun hv => ns i (both_endpoint_is_selected irrefl huv i hu hv)
    rw [hb,hb',y.fixed i (hy.symm ▸ hn),y'.fixed i (hy'.symm ▸ hn),hy,hy']
  · rw [x.fixed i (hx.symm ▸ hu),x'.fixed i (hx'.symm ▸ hu),hx,hx']

section Finite
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

@[simp] theorem flag_TMask (u v : V) (j : Fin 3) : flagAt (TMask u v) j = false := by
  by_cases h : v = u <;> simp [TMask,h]

theorem unselected_read (sym : Symmetric adj) (irrefl : Irreflexive adj) (u : V) (j : Fin 3)
    (ns : ∀ i, ¬ Ends (M := M) u (N.nbr u j) i) :
    ∃! c : AllIndex L, flagAt (allColumn N sym c u) j = true := by
  classical
  let v := N.nbr u j
  have huv : adj u v := adjPort N u j
  obtain ⟨x,y,hx,hy,hxy⟩ := liftedEdge L sym huv
  let c : AllIndex L := idxOf x
  have hey := (pieceMask_flag N x.bits u j).mpr ⟨x,y,hx,hy,rfl,hxy.2.symm⟩
  refine ⟨c,hey,?_⟩
  rintro (b|i|t) h
  · change flagAt (pieceMask N L b.val u) j = true at h
    obtain ⟨x',y',hx',hy',hb₁,hb₂⟩ := (pieceMask_flag N b.val u j).mp h
    have H := edge_bit_unique irrefl huv ns hx hy hx' hy' hxy.2 (hb₁.trans hb₂.symm)
    exact congrArg Sum.inl (Subtype.ext (hb₁.symm.trans H.symm))
  · change flagAt (DMask (M:=M) N sym i u) j = true at h
    obtain ⟨h₁,h₂⟩ := (DMask_flag N sym irrefl i u j).mp h
    exact (ns i (both_endpoint_is_selected irrefl huv i h₁ h₂)).elim
  · change flagAt (TMask t.val u) j = true at h
    simp at h

theorem edge_end_swap {u v : V} {i : I} (h : Ends (M := M) u v i) :
    Endpoint M i u ∧ Endpoint M i v := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨.inl h₁,.inr h₂⟩
  · exact ⟨.inr h₁,.inl h₂⟩

theorem selected_read_flags (sym : Symmetric adj) (irrefl : Irreflexive adj) (u : V) (j : Fin 3)
    (i : I) (h : Ends (M := M) u (N.nbr u j) i) :
    ∃ a b c : AllIndex L, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ p : AllIndex L, flagAt (allColumn N sym p u) j = true ↔ p = a ∨ p = b ∨ p = c := by
  classical
  let v := N.nbr u j
  obtain ⟨hu,hv⟩ := edge_end_swap h
  let x := endpointCopy L i u hu false
  let y := endpointCopy L i u hu true
  let a := idxOf x
  let b := idxOf y
  let c : AllIndex L := .inr (.inl i)
  have noab : a ≠ b := by
    intro he
    have eq : x.bits = y.bits := congrArg Subtype.val (Sum.inl.inj he)
    have H := congrFun eq i
    simp [x,y] at H
  have live_x : flagAt (allColumn N sym a u) j = true := by
    have hx : goodAt L x v := (goodAt_endpoint L x i hu (adjPort N u j)).mpr (.inl hv)
    obtain ⟨z,hz,hb⟩ := (goodAt_iff L x v).mp hx
    exact (pieceMask_flag N x.bits u j).mpr ⟨x,z,rfl,hz,rfl,hb⟩
  have live_y : flagAt (allColumn N sym b u) j = true := by
    have hx : goodAt L y v := (goodAt_endpoint L y i hu (adjPort N u j)).mpr (.inl hv)
    obtain ⟨z,hz,hb⟩ := (goodAt_iff L y v).mp hx
    exact (pieceMask_flag N y.bits u j).mpr ⟨y,z,rfl,hz,rfl,hb⟩
  have live_c : flagAt (allColumn N sym c u) j = true :=
    (DMask_flag N sym irrefl i u j).mpr ⟨hu,hv⟩
  refine ⟨a,b,c,noab,(by simp [a,c,idxOf]),(by simp [b,c,idxOf]),?_⟩
  intro p
  constructor
  · intro hp
    rcases p with B|j'|t
    · change flagAt (pieceMask N L B.val u) j = true at hp
      obtain ⟨z,_,hz,_,hB,_⟩ := (pieceMask_flag N B.val u j).mp hp
      have hh := endpointCopy_unique i hu hz (x := z)
      cases h' : z.bits i
      · have hb : B.val = x.bits := hB.symm.trans (congrArg Copy.bits (by simpa [x,h'] using hh)).symm
        exact .inl (congrArg Sum.inl (Subtype.ext hb))
      · have hb : B.val = y.bits := hB.symm.trans (congrArg Copy.bits (by simpa [y,h'] using hh)).symm
        exact .inr (.inl (congrArg Sum.inl (Subtype.ext hb)))
    · change flagAt (DMask (M := M) N sym j' u) j = true at hp
      have h' := (DMask_flag N sym irrefl j' u j).mp hp
      have eql := M.disjoint j' i u h'.1 hu
      exact .inr (.inr (by simp [c,eql]))
    · change flagAt (TMask t.val u) j = true at hp
      simp at hp
  · rintro (rfl|rfl|rfl) <;> assumption

theorem read_count_when_unselected (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (u : V) (j : Fin 3) (ns : ∀ i, ¬ Ends (M := M) u (N.nbr u j) i) :
    (Finset.univ.filter (fun c : AllIndex L => flagAt (allColumn N sym c u) j)).card = 1 := by
  classical
  obtain ⟨c,hc,hu⟩ := unselected_read N sym irrefl u j ns
  have eq : (Finset.univ.filter (fun p : AllIndex L => flagAt (allColumn N sym p u) j)) = {c} := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hu p,fun h => h.symm ▸ hc⟩
  simp [eq]

theorem read_count_when_selected (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (u : V) (j : Fin 3) (i : I) (h : Ends (M := M) u (N.nbr u j) i) :
    (Finset.univ.filter (fun c : AllIndex L => flagAt (allColumn N sym c u) j)).card = 3 := by
  classical
  obtain ⟨a,b,c,ha,hb,hc,wall⟩ := selected_read_flags N sym irrefl u j i h
  have eq : (Finset.univ.filter (fun p : AllIndex L => flagAt (allColumn N sym p u) j)) = {a,b,c} := by
    ext p
    simpa using wall p
  simp [eq,ha,hb,hc]

end Finite
#print axioms read_count_when_unselected
#print axioms read_count_when_selected
end TIR2.V88.Separators
