import M08V88BuildCover

namespace TIR2.V88.Separators

open TIR2.V57.Geometry TIR2.Amigo05.V70
variable {V I : Type*}
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} {L : SideLabels M}
variable (N : Numbering (adj := adj))

theorem disabled_one (irrefl : Irreflexive adj) {s t v : V} {j k : Fin 3}
    (hj : ¬ Enabled s t v (N.nbr v j)) (hk : ¬ Enabled s t v (N.nbr v k)) : j = k := by
  classical
  unfold Enabled at hj hk
  push_neg at hj hk
  apply N.inject v
  rcases hj with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rcases hk with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact hr.trans h₂.symm
  · exact ((endpoint_nbr_ne_self N irrefl v j) (hr.trans h₁.symm)).elim
  · exact ((endpoint_nbr_ne_self N irrefl v j) (hr.trans h₁.symm)).elim
  · exact hr.trans h₂.symm

theorem two_enabled (irrefl : Irreflexive adj) (s t v : V) :
    ∃ j k : Fin 3, j ≠ k ∧ Enabled s t v (N.nbr v j) ∧ Enabled s t v (N.nbr v k) := by
  classical
  by_cases h0 : Enabled s t v (N.nbr v 0)
  · by_cases h1 : Enabled s t v (N.nbr v 1)
    · exact ⟨0,1,by decide,h0,h1⟩
    · exact ⟨0,2,by decide,h0,Classical.byContradiction (fun h2 => (by decide : (1 : Fin 3) ≠ 2) (disabled_one N irrefl h1 h2))⟩
  · exact ⟨1,2,by decide,Classical.byContradiction (fun h1 => (by decide : (0 : Fin 3) ≠ 1) (disabled_one N irrefl h0 h1)),
      Classical.byContradiction (fun h2 => (by decide : (0 : Fin 3) ≠ 2) (disabled_one N irrefl h0 h2))⟩

theorem aux_kept {s t : V} (hopen : ∀ i, ¬ Ends (M := M) s t i) (i : I) :
    Enabled s t (M.left i) (M.right i) := by
  intro h
  exact hopen i (h.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.2.symm,h.1.symm⟩))

theorem DMask_minimal_after_open (L : SideLabels M) (sym : Symmetric adj) (irrefl : Irreflexive adj) (i : I)
    {s t : V} (hopen : ∀ i, ¬ Ends (M := M) s t i) :
    MinimalOpen N (Enabled s t) (DMask (M := M) N sym i) := by
  classical
  refine DMask_minimal N sym irrefl i ?_ (aux_kept hopen i)
  intro v hv
  obtain ⟨p,a,b,hpa,hpb,hab,hcol,hp,ha,hb⟩ :=
    colAt_endpoint N irrefl sym (endpointCopy L i v hv false) i hv
  by_cases he : Enabled s t v (N.nbr v a)
  · exact ⟨a,ha,he⟩
  · exact ⟨b,hb,Classical.byContradiction (fun h => hab (disabled_one N irrefl he h))⟩

section Finite
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem allColumn_minimal_after_open (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (c : AllIndex L) :
    MinimalOpen N (Enabled s t) (allColumn N sym c) := by
  rcases c with b|i|u
  · obtain ⟨x,hx⟩ := seenVec_exists b
    change MinimalOpen N (Enabled s t) (pieceMask N L b.val)
    rw [← hx]
    exact piece_minimal_after_open N sym irrefl cub bc hs hopen x
  · change MinimalOpen N (Enabled s t) (DMask (M := M) N sym i)
    exact DMask_minimal_after_open N L sym irrefl i hopen
  · change MinimalOpen N (Enabled s t) (TMask u.val)
    exact TMask_minimal_two N sym _ _ (endpoint_nbr_ne_self N irrefl u.val)
      (two_enabled N irrefl s t u.val)

noncomputable instance : Fintype {v : V // ∃ i, Endpoint M i v} := Fintype.ofFinite _
noncomputable instance : Fintype {v : V // ¬ ∃ i, Endpoint M i v} := Fintype.ofFinite _

theorem endpoints_card :
    Fintype.card {v : V // ∃ i, Endpoint M i v} = 2 * Fintype.card I := by
  classical
  let f : I × Bool → {v : V // ∃ i, Endpoint M i v} := fun pair =>
    if pair.2 then ⟨M.right pair.1, pair.1, .inr rfl⟩ else ⟨M.left pair.1,pair.1,.inl rfl⟩
  have H (i : I) (b : Bool) : Endpoint M i (f (i,b)).val := by cases b <;> simp [f,Endpoint]
  have hi : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    have e' : (f (i,b)).val = (f (j,c)).val := congrArg Subtype.val e
    have he := M.disjoint i j _ (H i b) (e'.symm ▸ H j c)
    subst j
    cases b <;> cases c <;> simp_all [f,M.distinct,Ne.symm (M.distinct i)]
  have hs : Function.Surjective f := by
    rintro ⟨v,i,hv⟩
    rcases hv with rfl|rfl
    · exact ⟨⟨i,false⟩,rfl⟩
    · exact ⟨⟨i,true⟩,rfl⟩
  simpa [Fintype.card_prod,Nat.mul_comm] using (Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

theorem trio_count : Fintype.card (TrioIndex M) = Fintype.card V - 2*Fintype.card I := by
  classical
  let e : TrioIndex M ≃ {v : V // ¬ ∃ i, Endpoint M i v} :=
    { toFun := fun v => ⟨v.val,fun ⟨i,hi⟩ => v.property i hi⟩
      invFun := fun v => ⟨v.val,fun i hi => v.property ⟨i,hi⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_subtype_compl,endpoints_card (M := M)]

theorem num_columns_after_open (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) :
    Fintype.card (AllIndex L) = Fintype.card V + 1 := by
  classical
  letI : Nonempty V := ⟨s⟩
  have hcard := seen_card L (enlarge_connected_of_open L sym irrefl cub bc hs hopen) Finset.univ
  have k := Fintype.card_le_of_injective
    (f := (Subtype.val : {v : V // ∃ i, Endpoint M i v} → V)) Subtype.val_injective
  rw [endpoints_card (M := M)] at k
  dsimp only [AllIndex,PieceIndex]
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,hcard,Finset.card_univ,trio_count]
  omega

end Finite
#print axioms allColumn_minimal_after_open
#print axioms num_columns_after_open
end TIR2.V88.Separators
