import TIR3MixtureAlgebra

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88
open TIR3.CutIndicators TIR3.MixtureAlgebra TIR3.RegionFamily
open TIR3.TreeConvexCover TIR3.TreePartitionExtract TIR3.PartitionCut

namespace TIR3.MixtureTransfer
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

noncomputable def cutSet {I : Type*} (R : I → Cells S → Prop) (P : Finset I) : Finset J :=
  Finset.univ.filter (split M S R P)

theorem cutSet_eq {I : Type*} (R : I → Cells S → Prop) (P : Finset I) :
    (fun j => j ∈ cutSet M S R P) = split M S R P := by
  funext j
  apply propext
  simp [cutSet]

theorem occursUnit_congr (A B : J → Prop) [dA : DecidablePred A] [dB : DecidablePred B]
    (e : A = B) (D : Finset (V × Fin 4)) : occursUnit M S L A D ↔ occursUnit M S L B D := by
  subst B
  cases Subsingleton.elim dB dA
  exact Iff.rfl

theorem unit_agrees {s t : V} {q : E} (hs : Adjacent G s t) (bc : Biconn (Adjacent G))
    (ho : ∀ i, ¬ Ends (M := M) s t i)
    (z : LCols (openSig L q) → ℝ) [d : DecidableEq {c // 0 < z c}] (nz : ∀ c, 0 ≤ z c)
    (R : {c // 0 < z c} → Cells S → Prop) (p : Finset {c // 0 < z c} → ℝ)
    (mix : Mix R (fun i => if ∃ v, R i v then z i.val else 0) 1 p)
    (good : ∀ i, Good M S L i.val.val (R i))
    (cols : ∀ P, 0 < p P → ∀ i ∈ P, (∃ c, R i c) ∧ Conn (cellGraph S).Adj (R i))
    (unitLaw : ∀ i, (∑ P : Finset {c // 0 < z c},
      if occursUnit M S L (split M S R P) i.val.val then p P else 0) =
        if (∃ c, R i c) then z i.val else 0)
    (c : LCols (openSig L q)) (U : Unit c.val) :
    expectation M S L q (push p (cutSet M S R)) c = z c := by
  classical
  unfold expectation
  rw [push_sum]
  have change_point (P : Finset {c // 0 < z c}) :
      p P * indicator M S L q (· ∈ cutSet M S R P) c =
        if occursUnit M S L (split M S R P) c.val then p P else 0 := by
    rw [indicator,(occurs_unit_iff M S L _ U),occursUnit_congr M S L _ _ (cutSet_eq M S R P)]
    split <;> simp
  simp only [change_point]
  rcases (nz c).eq_or_lt with h|h
  · rw [← h]
    apply Finset.sum_eq_zero
    intro P _
    rcases (mix.1 P).eq_or_lt with hh|hh
    · simp [← hh]
    · rw [if_neg]
      show ¬ occursUnit M S L (split M S R P) c.val
      intro hx
      obtain ⟨k,hk⟩ := hx
      obtain ⟨i,hi,H⟩ := literal_of_piece M S L R P (mix.2.1 P hh) bc hs ho
        (fun i hi => (cols P hh i hi).2) k
      rcases good i with ⟨_,_,_,eq⟩|⟨_,n⟩
      · have E : i.val = c := Subtype.ext (eq.symm.trans ((congrArg toPointSet H).trans hk))
        have pz : 0 < z c := E ▸ i.property
        linarith
      · obtain ⟨v,hv⟩ := (cols P hh i hi).1
        exact n v hv
  · let i : {c // 0 < z c} := ⟨c,h⟩
    have nonempty : ∃ v, R i v := by
      rcases good i with ⟨_,ne,_,_⟩|⟨no,_⟩
      · exact ne
      · have hc : c.val.Nonempty := c.property.1
        obtain ⟨⟨v,j⟩,hj⟩ := hc
        have g : 0 < (atVertex c.val v).card := Finset.card_pos.mpr
          ⟨(v,j),Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
        have b := U v
        exact (no v (by change (atVertex c.val v).card = 1; omega)).elim
    exact (unitLaw i).trans (if_pos nonempty)

end TIR3.MixtureTransfer
#print axioms TIR3.MixtureTransfer.unit_agrees
