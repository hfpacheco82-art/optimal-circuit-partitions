import CP07V99Cross

namespace TIR2.CP07.V99

def edgeAdds (a del : Nat) (e : Edge) (i : Nat) : Prop :=
  e.1 ≠ del ∧ e.2 ≠ del ∧
  (a.testBit e.1 = true ∨ a.testBit e.2 = true) ∧ (i = e.1 ∨ i = e.2)

private theorem testBit_mark (i x : Nat) :
    (1 <<< x).testBit i = true ↔ i = x := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  have h : ∀ j, (1 : Nat).testBit j = true ↔ j = 0 := by
    intro j
    cases j with
    | zero => decide
    | succ j =>
      have h := Nat.testBit_lt_two_pow (x := 1) (i := j+1)
        (lt_of_lt_of_le (by decide : 1 < 2^1) (pow_le_pow_right' (by decide : (1:Nat) ≤ 2) (by omega)))
      simp [h]
  rw [h]
  omega

private theorem close_fold_bits (es : List Edge) (a del b i : Nat) :
    (es.foldl (fun c e =>
      if e.1 == del || e.2 == del then c else
      if a.testBit e.1 || a.testBit e.2 then c ||| (1 <<< e.1) ||| (1 <<< e.2) else c) b).testBit i = true ↔
      b.testBit i = true ∨ ∃ e ∈ es, edgeAdds a del e i := by
  induction es generalizing b with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons,exists_eq_or_imp]
    by_cases hd : (e.1 == del || e.2 == del) = true
    · have hnot : ¬ edgeAdds a del e i := by
        simpa [Bool.or_eq_true,beq_iff_eq,edgeAdds] using
          (show (e.1 = del ∨ e.2 = del) → ¬ edgeAdds a del e i from by
            unfold edgeAdds; tauto) (by simpa using hd)
      simp [hd,hnot]
    · have ha : e.1 ≠ del ∧ e.2 ≠ del := by
        simpa [Bool.or_eq_true,beq_iff_eq,not_or] using hd
      by_cases hh : (a.testBit e.1 || a.testBit e.2) = true
      · rw [if_neg hd,if_pos hh]
        simp only [Nat.testBit_or,Bool.or_eq_true,testBit_mark]
        have hbits : a.testBit e.1 = true ∨ a.testBit e.2 = true := by simpa using hh
        have hE : edgeAdds a del e i ↔ i = e.1 ∨ i = e.2 :=
          ⟨fun h => h.2.2.2,fun h => ⟨ha.1,ha.2,hbits,h⟩⟩
        simp only [hE,or_assoc]
      · simp [hd,hh,edgeAdds,ha,
          show ¬ (a.testBit e.1 = true ∨ a.testBit e.2 = true) from by simpa using hh]

theorem closeStep_bits (es : List Edge) (del a i : Nat) :
    (closeStep es del a).testBit i = true ↔
      a.testBit i = true ∨ ∃ e ∈ es, edgeAdds a del e i :=
  close_fold_bits es a del a i

def InRangeCut (n : Nat) (es : List Edge) (del : Nat) : Prop :=
  ∀ U : Finset Nat, U.Nonempty → U ⊆ (Finset.range n).erase del →
    (∃ i ∈ (Finset.range n).erase del, i ∉ U) →
    ∃ e ∈ es, e.1 ≠ del ∧ e.2 ≠ del ∧
       ((e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U))

private def reach (es : List Edge) (del st : Nat) : Nat → Nat
  | 0 => 1 <<< st
  | r+1 => closeStep es del (reach es del st r)

private theorem range_fold (es : List Edge) (del st r : Nat) :
    (List.range r).foldl (fun a _ => closeStep es del a) (1 <<< st) = reach es del st r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ,List.foldl_append,ih]
    rfl

/-- If the finite graph crosses every nontrivial cut after the deletion,
the exact bounded bitset propagation used by the verifier accepts it. -/
theorem connected_of_cut (n del : Nat) (es : List Edge) (hn : 2 ≤ n)
    (hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hc : InRangeCut n es del) :
    connected n es del = true := by
  let st : Nat := if del == 0 then 1 else 0
  let T := (Finset.range n).erase del
  let U (r : Nat) := T.filter (fun i => (reach es del st r).testBit i = true)
  have hst : st ∈ T := by
    by_cases h : del = 0 <;> simp [st,T,h] <;> omega
  have inv (r i : Nat) (h : (reach es del st r).testBit i = true) : i ∈ T := by
    induction r with
    | zero =>
      have h0 := (testBit_mark i st).mp h
      simpa [h0] using hst
    | succ r ih =>
      change (closeStep es del (reach es del st r)).testBit i = true at h
      obtain ht|⟨e,he,h1,h2,_,hidx⟩ := (closeStep_bits ..).mp h
      · exact ih ht
      · obtain rfl|rfl := hidx
        · exact Finset.mem_erase.mpr ⟨h1, Finset.mem_range.mpr (hr e he).1⟩
        · exact Finset.mem_erase.mpr ⟨h2, Finset.mem_range.mpr (hr e he).2⟩
  have sub (r : Nat) : U r ⊆ T := Finset.filter_subset _ _
  have memU (r i : Nat) : i ∈ U r ↔ (reach es del st r).testBit i = true :=
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨inv _ _ h,h⟩⟩
  have inc (r : Nat) : U r ⊆ U (r+1) := by
    intro i hi
    exact (memU _ _).mpr ((closeStep_bits ..).mpr (Or.inl ((memU _ _).mp hi)))
  have stU (r : Nat) : st ∈ U r := by
    induction r with
    | zero => exact (memU _ _).mpr ((testBit_mark _ _).mpr rfl)
    | succ r ih => exact inc r ih
  have growth (r : Nat) (h : U r ≠ T) : (U r).card < (U (r+1)).card := by
    have hex : ∃ i ∈ T, i ∉ U r := by
      by_contra! h'
      exact h (Finset.Subset.antisymm (sub r) h')
    obtain ⟨e,he,hd1,hd2,H⟩ := hc (U r) ⟨st,stU r⟩ (sub r) hex
    have strict (j : Nat) (hj : j ∉ U r)
      (hp : (reach es del st r).testBit e.1 = true ∨ (reach es del st r).testBit e.2 = true)
      (hj' : j = e.1 ∨ j = e.2) : (U r).card < (U (r+1)).card := by
      have hh := (memU (r+1) j).mpr ((closeStep_bits ..).mpr
        (Or.inr ⟨e,he,hd1,hd2,hp,hj'⟩))
      exact Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr
        ⟨inc r,fun heq => hj (heq ▸ hh)⟩)
    obtain h|h := H
    · exact strict e.2 h.2 (Or.inl ((memU _ _).mp h.1)) (Or.inr rfl)
    · exact strict e.1 h.2 (Or.inr ((memU _ _).mp h.1)) (Or.inl rfl)
  have bound : ∀ r, U r = T ∨ r+1 ≤ (U r).card := by
    intro r
    induction r with
    | zero => exact Or.inr (Finset.card_pos.mpr ⟨st,stU 0⟩)
    | succ r ih =>
      obtain h|h := ih
      · exact Or.inl (Finset.Subset.antisymm (sub _) (h ▸ inc r))
      · by_cases he : U r = T
        · exact Or.inl (Finset.Subset.antisymm (sub _) (he ▸ inc r))
        · have hg := growth r he
          exact Or.inr (by omega)
  have hT : T.card ≤ n := (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)
  have full : U n = T := (bound n).resolve_right (by
    have h := (Finset.card_le_card (sub n)).trans hT
    omega)
  unfold connected
  change ((List.range n).foldl _ (1 <<< st) == _) = true
  rw [beq_iff_eq,range_fold]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff]
  rw [← memU,full]
  rw [show (1 <<< n)-1 = 2^n-1 by simp [Nat.shiftLeft_eq]]
  simp only [T,Finset.mem_erase,Finset.mem_range,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one]
  by_cases hn' : i < n <;> by_cases he : i = del
  · have hd : del < n := he ▸ hn'
    simp [he,hd,hn']
  · have H : (1 <<< del).testBit i = false := Bool.eq_false_iff.mpr ((testBit_mark _ _).not.mpr he)
    by_cases hd : del < n <;> simp [he,hd,hn',H]
  · have hd : ¬ del < n := he ▸ hn'
    simp [he,hd,hn']
  · have H : (1 <<< del).testBit i = false := Bool.eq_false_iff.mpr ((testBit_mark _ _).not.mpr he)
    by_cases hd : del < n <;> simp [he,hd,hn',H]

#print axioms connected_of_cut
end TIR2.CP07.V99
