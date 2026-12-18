import M08V87GraphReadout
import M08V87STOrder

open TIR2.V57.Geometry TIR2.V80
namespace TIR2.V87.NetworkOpening
open TIR2.V87.STOrder

noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)
variable {s t : V} {q : E} (hst : s ≠ t) (he : G.ends q = {s,t})
variable {f : V → ℕ} (st : STPartial G Finset.univ f s t)

private def prelabel (v : V) : Fin 3 ≃ {e : E // e ∈ ports G v} :=
  (show {e : E // e ∈ ports G v} ≃ Fin 3 from
    (Fintype.card_coe (ports G v)).trans (G.cubic v) ▸ Fintype.equivFin _).symm

private def down (f : V → ℕ) (v : V) (e : E) : Bool :=
  if e = q then decide (v = s) else decide (∃ w, w ∈ G.ends e ∧ f w < f v)

include st in
private lemma cap_left (e : E) (hn : e ≠ q) :
    down G (s := s) (q := q) f s e = false := by
  rw [down,if_neg hn]
  apply decide_eq_false
  intro h
  obtain ⟨w,_,hw⟩ := h
  by_cases hh : w = s
  · rw [hh] at hw
    omega
  · exact (not_lt_of_ge (st.first w (Finset.mem_univ _) hh).le) hw

include st in
private lemma cap_right (e : E) (hn : e ≠ q) (ht : t ∈ G.ends e) :
    down G (s := s) (q := q) f t e = true := by
  rw [down,if_neg hn]
  apply decide_eq_true
  obtain ⟨w,y,hnwy,hh⟩ := (Finset.card_eq_two.mp (G.loopless e))
  rw [hh] at ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact ⟨y, by simp [hh],st.last _ (Finset.mem_univ _) hnwy.symm⟩
  · have hh' : t = y := by simpa using ht
    subst t
    exact ⟨w,by simp [hh],st.last _ (Finset.mem_univ _) hnwy⟩

private lemma local_bool_structure :
    ∀ P : Fin 3 → Bool,
      (∃ i, P i = true) → (∃ i, P i = false) →
      ∃ k b, ∀ i, P i = (if i = k then b else !b) := by decide

include he in
private lemma label_at_neq {v : V} (hv : v ≠ s) (hw : v ≠ t) (i : Fin 3) :
    (prelabel G v i).val ≠ q := by
  intro hn
  have hh := (mem_ports G v _).mp (prelabel G v i).property
  rw [hn,he] at hh
  have hp : v = s ∨ v = t := by simpa using hh
  exact hp.elim hv hw

private lemma addressee_down {v w : V} {e : E}
    (hn : e ≠ q) (hedge : G.ends e = {v,w}) (hne : v ≠ w) :
    down G (s := s) (q := q) f v e = true ↔ f w < f v := by
  rw [down,if_neg hn,decide_eq_true_iff]
  constructor
  · rintro ⟨u,hu,hlt⟩
    rw [hedge] at hu
    rcases (Finset.mem_insert.mp hu) with rfl|hu
    · exact (lt_irrefl _ hlt).elim
    · rwa [Finset.mem_singleton.mp hu] at hlt
  · exact fun h => ⟨w,by simp [hedge],h⟩

include hst he st in
private lemma local_pattern (v : V) :
    ∃ k b,
      (v = s ∨ v = t → (prelabel G v k).val = q) ∧
      ∀ i, down G (s := s) (q := q) f v (prelabel G v i).val =
        (if i = k then b else !b) := by
  classical
  by_cases hs : v = s
  · subst v
    let eq := prelabel G s
    let e : {a : E // a ∈ ports G s} := ⟨q,(mem_ports G s q).mpr (by simp [he])⟩
    let k := eq.symm e
    have leq (i : Fin 3) : (eq i).val = q ↔ i = k := by
      exact ⟨fun h => eq.injective ((Subtype.ext h).trans (eq.apply_symm_apply e).symm),
        fun h => by rw [h]; exact congrArg Subtype.val (eq.apply_symm_apply e)⟩
    refine ⟨k,true,fun _ => (leq k).mpr rfl,?_⟩
    intro i
    change down G f s (eq i).val = _
    by_cases h : i = k
    · rw [down,if_pos ((leq _).mpr h),if_pos h]
      simp
    · simp only [h,if_false,Bool.not_true]
      exact cap_left G st _ (fun h' => h ((leq _).mp h'))
  by_cases ht : v = t
  · subst v
    let eq := prelabel G t
    let e : {a : E // a ∈ ports G t} := ⟨q,(mem_ports G t q).mpr (by simp [he])⟩
    let k := eq.symm e
    have leq (i : Fin 3) : (eq i).val = q ↔ i = k := by
      exact ⟨fun h => eq.injective ((Subtype.ext h).trans (eq.apply_symm_apply e).symm),
        fun h => by rw [h]; exact congrArg Subtype.val (eq.apply_symm_apply e)⟩
    refine ⟨k,false,fun _ => (leq k).mpr rfl,?_⟩
    intro i
    change down G f t (eq i).val = _
    by_cases h : i = k
    · rw [down,if_pos ((leq _).mpr h),if_pos h]
      simp [hst.symm]
    · simp only [h,if_false,Bool.not_false]
      exact cap_right G st _ (fun h' => h ((leq _).mp h')) ((mem_ports G t _).mp (eq i).property)
  · let eq := prelabel G v
    have orient (w : V) (hw : w ≠ v) (e : E) (he' : G.ends e = {v,w}) :
        ∃ i : Fin 3, down G (s := s) (q := q) f v (eq i).val = true ↔ f w < f v := by
      let g : {a : E // a ∈ ports G v} := ⟨e, (mem_ports G v _).mpr (by simp [he'])⟩
      let i := eq.symm g
      have hh : (eq i).val = e := congrArg Subtype.val (eq.apply_symm_apply g)
      exact ⟨i, addressee_down G (s := s) (f := f) (label_at_neq G he hs ht i) (hh.symm ▸ he') hw.symm⟩
    obtain ⟨w,_,⟨hw,e,hedge⟩,hfv⟩ := st.preceding v (Finset.mem_univ _) hs
    have hed' : G.ends e = {v,w} := by rwa [Finset.pair_comm]
    obtain ⟨i,hi⟩ := orient w hw e hed'
    obtain ⟨w',_,⟨hw',e',hedge'⟩,hfv'⟩ := st.following v (Finset.mem_univ _) ht
    obtain ⟨j,hj⟩ := orient w' hw'.symm e' hedge'
    obtain ⟨k,b,hk⟩ := local_bool_structure
      (fun r => down G (s := s) (q := q) f v (eq r).val) ⟨i,hi.mpr hfv⟩
      ⟨j,Bool.eq_false_of_not_eq_true (fun hn => (not_lt_of_ge hfv'.le) (hj.mp hn))⟩
    exact ⟨k,b,by tauto,hk⟩

include st in
/-- Recover, for each prescribed opened edge, actual labels and the
bipolar orientation used by the 16-mask price table. -/
theorem exists_labels_of_st_rank :
    ∃ (ell : Labels G s t q) (o : BipolarData (incidence ell hst he)), o.rank = f := by
  classical
  choose k b hk using fun v => local_pattern G hst he st v
  let lab (v : V) : Fin 3 ≃ {e : E // e ∈ ports G v} :=
    (Equiv.swap 0 (k v)).trans (prelabel G v)
  have hc (v : V) (i : Fin 3) :
      down G (s := s) (q := q) f v (lab v i).val = (if i = 0 then b v else !(b v)) := by
    change down G f v (prelabel G v (Equiv.swap 0 (k v) i)).val = _
    rw [(hk v).2]
    have hswap : Equiv.swap 0 (k v) i = k v ↔ i = 0 :=
      ⟨fun h => (Equiv.swap 0 (k v)).injective (h.trans (Equiv.swap_apply_left _ _).symm),
       fun h => h ▸ Equiv.swap_apply_left _ _⟩
    simp [hswap]
  let ell : Labels G s t q :=
    ⟨lab,by simpa [lab] using (hk s).1 (.inl rfl),by simpa [lab] using (hk t).1 (.inr rfl)⟩
  refine ⟨ell,⟨f, fun a b h => st.inj a (Finset.mem_univ _) b (Finset.mem_univ _) h, b,?_⟩,rfl⟩
  intro v i w j hm
  obtain ⟨hn,hj,hq⟩ := hm
  have hv := (mem_ports G v _).mp (lab v i).property
  have hw := (mem_ports G w _).mp (lab w j).property
  change (lab v i).val = (lab w j).val at hj
  rw [← hj] at hw
  change (lab v i).val ≠ q at hq
  have hends : G.ends (lab v i).val = {v,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hv,Finset.singleton_subset_iff.mpr hw⟩
    · simp [G.loopless,hn]
  change f w < f v ↔ (if i = 0 then b v else !(b v)) = true
  rw [← hc]
  exact (addressee_down G (s := s) (f := f) hq hends hn).symm

include st in
theorem exists_labels_of_st_full :
    ∃ (ell : Labels G s t q) (o : BipolarData (incidence ell hst he)),
      o.rank = f ∧ o.minorityDown s = true ∧ o.minorityDown t = false := by
  obtain ⟨ell,o,hr⟩ := exists_labels_of_st_rank G hst he st
  refine ⟨ell,o,hr,?_,?_⟩
  · obtain ⟨x,j,hx⟩ := (incidence ell hst he).high_has_mate s 1 (by decide)
    have hne : x ≠ s := hx.1.symm
    have hh := st.first x (Finset.mem_univ _) hne
    have hR := o.orientation hx
    rw [hr] at hR
    cases hp : o.minorityDown s
    · exact False.elim ((not_lt_of_ge hh.le) (hR.mpr (by simp [hp])))
    · rfl
  · obtain ⟨x,j,hx⟩ := (incidence ell hst he).high_has_mate t 1 (by decide)
    have hne : x ≠ t := hx.1.symm
    have hh := st.last x (Finset.mem_univ _) hne
    have hR := o.orientation hx
    rw [hr] at hR
    have hf := hR.mp hh
    simpa using hf

include st in
theorem exists_labels_of_st :
    ∃ ell : Labels G s t q, Nonempty (BipolarData (incidence ell hst he)) := by
  obtain ⟨ell,o,_⟩ := exists_labels_of_st_rank G hst he st
  exact ⟨ell,⟨o⟩⟩

theorem exists_bipolar_labels (bc : TIR2.V88.Separators.Biconn (Adjacent G)) :
    ∃ ell : Labels G s t q, Nonempty (BipolarData (incidence ell hst he)) := by
  obtain ⟨f,o⟩ := exists_st_order G bc ⟨hst,q,he⟩
  exact exists_labels_of_st G hst he o

include st in
/-- Removing the opening edge leaves the graph connected: predecessors
    supply all vertices other than the terminal vertex, which has another
    neighbor by cubicity. -/
theorem open_connected_of_st (ell : Labels G s t q) :
    ∀ v, Relation.ReflTransGen (incidence ell hst he).adj s v := by
  let B := incidence ell hst he
  have int_adj {u v : V} (ha : Adjacent G u v)
      (hx : ¬ (u = s ∧ v = t)) (hy : ¬ (u = t ∧ v = s)) : B.adj u v := by
    have hc := (capAdj_iff ell hst he u v).mpr ha
    exact hc.resolve_right (fun h => h.elim hx hy)
  have lower (v : V) (hv : v ≠ t) : Relation.ReflTransGen B.adj s v := by
    let P (n : ℕ) := ∀ v : V, f v = n → v ≠ t → Relation.ReflTransGen B.adj s v
    have IH (n : ℕ) : P n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro w hw hwt
          by_cases hws : w = s
          · subst w
            exact Relation.ReflTransGen.refl
          obtain ⟨x,_,ha,hlt⟩ := st.preceding w (Finset.mem_univ _) hws
          have hxt : x ≠ t := by
            intro hx
            have hh := st.last w (Finset.mem_univ _) hwt
            rw [hx] at hlt
            omega
          exact (ih (f x) (by omega) x rfl hxt).tail
            (int_adj ha (fun h => hwt h.2) (fun h => hxt h.1))
    exact IH (f v) v rfl hv
  intro v
  by_cases hv : v ≠ t
  · exact lower v hv
  · have hv' : v = t := Classical.not_not.mp hv
    subst v
    have he' : G.ends q = {t,s} := by rw [he,Finset.pair_comm]
    obtain ⟨x,hx⟩ := nonterminal_neighbor G he'
    have hxt : x.val ≠ t := fun h => x.property (by simp [h])
    have hxs : x.val ≠ s := fun h => x.property (by simp [h])
    exact (lower x hxt).tail
      (int_adj (adjacent_symm G hx) (fun h => hxs h.1) (fun h => hxt h.1))

theorem exists_bipolar_open_connected (bc : TIR2.V88.Separators.Biconn (Adjacent G)) :
    ∃ ell : Labels G s t q,
      Nonempty (BipolarData (incidence ell hst he)) ∧
      ∀ v, Relation.ReflTransGen (incidence ell hst he).adj s v := by
  obtain ⟨f,o⟩ := exists_st_order G bc ⟨hst,q,he⟩
  obtain ⟨ell,ho⟩ := exists_labels_of_st G hst he o
  exact ⟨ell,ho,open_connected_of_st G hst he o ell⟩

end
end TIR2.V87.NetworkOpening
