import TIR3TreePartitionExtract

open scoped BigOperators Classical
open TIR2.V88.Separators TIR3.TreePartitionExtract

namespace TIR3.TreeConvexCover
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (G : SimpleGraph V) (R : I → V → Prop)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

noncomputable def marg (z : Finset I → ℝ) (i : I) := ∑ P, if i ∈ P then z P else 0

def Mix (w : I → ℝ) (t : ℝ) (z : Finset I → ℝ) : Prop :=
  (∀ P, 0 ≤ z P) ∧ (∀ P, 0 < z P → Partition R P) ∧ (∑ P, z P) = t ∧ ∀ i, marg z i = w i

theorem single_at {P : Finset I} (part : Partition R P) (a : ℝ) (v : V) :
    atCell R (fun i => if i ∈ P then a else 0) v = a := by
  obtain ⟨j,hj,hv⟩ := part.2 v
  unfold atCell
  have E (i : I) (hi : i ∈ (Finset.univ : Finset I)) :
      (if R i v then (if i ∈ P then a else 0) else 0) = if i = j then a else 0 := by
    by_cases h : i = j
    · subst i; simp [hj,hv]
    · have h' : ¬(R i v ∧ i ∈ P) := fun ⟨hR,iP⟩ => h (part.1 i iP j hj v hR hv)
      by_cases hR : R i v
      · have hiP : i ∉ P := fun hp => h' ⟨hR,hp⟩
        simp [h,hR,hiP]
      · simp [h,hR]
  rw [Finset.sum_congr rfl E]
  simp

theorem extend (w : I → ℝ) (t d : ℝ) (P : Finset I) (part : Partition R P)
    (hd : 0 ≤ d) (z : Finset I → ℝ)
    (h : Mix R (fun i => w i - if i ∈ P then d else 0) (t - d) z) :
    Mix R w t (fun Q => z Q + if Q = P then d else 0) := by
  obtain ⟨nonneg,part',total,mg⟩ := h
  refine ⟨fun Q => add_nonneg (nonneg Q) (by split <;> simp [hd]),?_,?_,?_⟩
  · intro Q hQ
    by_cases h : Q = P
    · exact h.symm ▸ part
    · apply part' Q
      simpa [h] using hQ
  · simp [Finset.sum_add_distrib,total]
  · intro i
    have H (Q : Finset I) (hQ : Q ∈ (Finset.univ : Finset (Finset I))) :
        (if i ∈ Q then z Q + (if Q = P then d else 0) else 0) =
        (if i ∈ Q then z Q else 0) + (if Q = P then (if i ∈ P then d else 0) else 0) := by
      by_cases e : Q = P
      · subst Q; by_cases hi : i ∈ P <;> simp [hi]
      · simp [e]
    unfold marg at *
    rw [Finset.sum_congr rfl H,Finset.sum_add_distrib,mg i]
    simp

theorem mixture (T : G.IsTree) (rc : ∀ i, Conn G.Adj (R i))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (nonempty : ∀ i, 0 < w i → ∃ v, R i v)
    (t : ℝ) (cover : ∀ v, atCell R w v = t) :
    ∃ z, Mix R w t z := by
  classical
  let support (w : I → ℝ) := Finset.univ.filter (fun i => 0 < w i)
  have gen (n : ℕ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
      (ne : ∀ i, 0 < w i → ∃ v, R i v) (t : ℝ)
      (cv : ∀ v, atCell R w v = t) (hn : (support w).card = n) :
      ∃ z, Mix R w t z := by
    induction n using Nat.strong_induction_on generalizing w t with
    | h n ih =>
      have tn : 0 ≤ t := by
        let v := Classical.choice T.isConnected.nonempty
        rw [← cv v]
        exact Finset.sum_nonneg (fun i _ => by split <;> simp [hw])
      rcases tn.eq_or_lt with ht|ht
      · have w0 (i : I) : w i = 0 := by
          apply (hw i).antisymm'
          by_contra! h
          obtain ⟨v,hv⟩ := ne i h
          have E := Finset.single_le_sum (s := Finset.univ)
            (f := fun i => if R i v then w i else 0)
            (fun j _ => by change 0 ≤ (if R j v then w j else 0); split <;> simp [hw]) (Finset.mem_univ i)
          dsimp only at E
          rw [if_pos hv,show (∑ i, if R i v then w i else 0) = 0 from (cv v).trans ht.symm] at E
          exact (not_le_of_gt h) E
        exact ⟨fun _ => 0,by simp [Mix,ht.symm,w0,marg]⟩
      · obtain ⟨P,part,pos⟩ := extract G R T rc w hw t ht cv
        obtain ⟨i,hi,_⟩ := part.2 (Classical.choice T.isConnected.nonempty)
        obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image P w ⟨i,hi⟩
        let d := w j
        have hp : 0 < d := pos j hj
        let w' i := w i - if i ∈ P then d else 0
        have nonneg (i : I) : 0 ≤ w' i := by
          by_cases h : i ∈ P
          · simpa [w',h,sub_nonneg] using hmin i h
          · simp [w',h,hw]
        have le (i : I) : w' i ≤ w i := by
          apply sub_le_self
          split <;> simp [hp.le]
        have sv (v : V) : atCell R w' v = t - d := by
          have E (i : I) (hi : i ∈ (Finset.univ : Finset I)) :
              (if R i v then w' i else 0) =
              (if R i v then w i else 0) - (if R i v then (if i ∈ P then d else 0) else 0) := by
            by_cases h : R i v <;> simp [w',h]
          unfold atCell
          rw [Finset.sum_congr rfl E,Finset.sum_sub_distrib,
            show (∑ i, if R i v then w i else 0) = t from cv v,
            show (∑ i, if R i v then (if i ∈ P then d else 0) else 0) = d from single_at R part d v]
        have lt : support w' ⊂ support w := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨fun i e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp e).2.trans_le (le i)⟩,?_⟩
          intro eq
          have H : j ∈ support w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
          have hh := (Finset.mem_filter.mp (eq.symm ▸ H : j ∈ support w')).2
          exact (lt_irrefl 0) (by simpa [w',hj,d] using hh)
        obtain ⟨z,hz⟩ := ih _ ((Finset.card_lt_card lt).trans_le (le_of_eq hn)) w' nonneg
          (fun i h => ne i (h.trans_le (le i))) (t-d) sv rfl
        exact ⟨_,extend R w t d P part hp.le z hz⟩
  exact gen _ w hw nonempty t cover rfl

theorem probability (T : G.IsTree) (rc : ∀ i, Conn G.Adj (R i))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (nonempty : ∀ i, 0 < w i → ∃ v, R i v)
    (cover : ∀ v, atCell R w v = 1) :
    ∃ z : Finset I → ℝ, Mix R w 1 z :=
  mixture G R T rc w hw nonempty 1 cover

end TIR3.TreeConvexCover
#print axioms TIR3.TreeConvexCover.probability
