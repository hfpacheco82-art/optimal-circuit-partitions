import CP07V96Overlap

open scoped BigOperators
open Finset

namespace TIR2.CP07.V96
noncomputable section
open Classical

variable {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]

abbrev OverlapComponents (p : E → L) (q : E → R) :=
  Components (leftEndpoint p) (rightEndpoint q)

def overlapComponent (p : E → L) (q : E → R) : L ⊕ R → OverlapComponents p q :=
  component (leftEndpoint p) (rightEndpoint q)

/-- Type 0: closed left; type 1: closed right; type 2: passage. -/
def pieceType (u : L) (v : R) : L ⊕ R → Fin 3
  | .inl a => if a = u then 2 else 0
  | .inr b => if b = v then 2 else 1

variable (p : E → L) (q : E → R) (u : L) (v : R)

def pieceSet (c : OverlapComponents p q) (j : Fin 3) : Finset (L ⊕ R) :=
  univ.filter (fun x => overlapComponent p q x = c ∧ pieceType u v x = j)

def componentCounts (c : OverlapComponents p q) : ComponentCounts :=
  ⟨(pieceSet p q u v c 0).card, (pieceSet p q u v c 1).card,
    decide (pieceSet p q u v c 2).Nonempty⟩

def rowSelection (H : Finset E) : Finset (L ⊕ R) :=
  selected (incidence (leftEndpoint p) (rightEndpoint q) (indicator H))

def effectAt (H : Finset E) (c : OverlapComponents p q) : ℤ :=
  ((rowSelection p q H ∩ pieceSet p q u v c 0).card : ℤ)
    - (rowSelection p q H ∩ pieceSet p q u v c 1).card

lemma card_split (Q : Finset (L ⊕ R)) (c : OverlapComponents p q) :
    (Q.filter (overlapComponent p q · = c)).card =
      (Q ∩ pieceSet p q u v c 0).card + (Q ∩ pieceSet p q u v c 1).card +
      (Q ∩ pieceSet p q u v c 2).card := by
  let T := Q.filter (overlapComponent p q · = c)
  have he (j : Fin 3) : T.filter (pieceType u v · = j) = Q ∩ pieceSet p q u v c j := by
    ext x
    simp [T,pieceSet,and_assoc]
  have h := Finset.sum_card_fiberwise_eq_card_filter T (Finset.univ : Finset (Fin 3)) (pieceType u v)
  have ht : T.filter (fun _ => True) = T := by ext; simp
  simp only [Finset.mem_univ,ht] at h
  simp only [he,Fin.sum_univ_three] at h
  change T.card = _
  omega

variable [Fintype (OverlapComponents p q)]

/-- For every component choose independently a local effect in its exact
interval; a single set of physical occurrences realizes them all. -/
theorem simultaneous_effect_iff (z : OverlapComponents p q → ℤ) :
    (∃ H : Finset E, ∀ c, effectAt p q u v H c = z c) ↔
    ∀ c, LocalEffect (componentCounts p q u v c).left
      (componentCounts p q u v c).right (componentCounts p q u v c).free (z c) := by
  constructor
  · rintro ⟨H,h⟩ c
    let Q := rowSelection p q H
    have hQ := (incidence_indicator_iff (leftEndpoint p) (rightEndpoint q) Q).mp
      ⟨H,(indicator_selected _).symm⟩ c
    apply (effectFrom_iff_local (pieceSet p q u v c 0) (pieceSet p q u v c 1)
      (pieceSet p q u v c 2) (z c)).mp
    refine ⟨Q ∩ pieceSet p q u v c 0,inter_subset_right,
      Q ∩ pieceSet p q u v c 1,inter_subset_right,Q ∩ pieceSet p q u v c 2,inter_subset_right,?_,?_⟩
    · simpa [overlapComponent, ← card_split p q u v Q c] using hQ
    · exact (h c).symm
  · intro h
    have H (c : OverlapComponents p q) : EffectFrom (pieceSet p q u v c 0)
      (pieceSet p q u v c 1) (pieceSet p q u v c 2) (z c) :=
      (effectFrom_iff_local ..).mpr (h c)
    choose Ls Lsub Rs Rsub Us Usub hEven hZ using H
    let Q := univ.biUnion (fun c => Ls c ∪ Rs c ∪ Us c)
    have hMem (x : L ⊕ R) (c : OverlapComponents p q) (j : Fin 3)
        (hp : x ∈ pieceSet p q u v c j) :
        x ∈ Q ↔ x ∈ Ls c ∨ x ∈ Rs c ∨ x ∈ Us c := by
      have hd : overlapComponent p q x = c := (Finset.mem_filter.mp hp).2.1
      constructor
      · intro hx
        obtain ⟨d,hd₁,hd₂⟩ := Finset.mem_biUnion.mp hx
        simp only [mem_union] at hd₂
        have hdc : overlapComponent p q x = d := by
          rcases hd₂ with (hl|hr)|hu
          · exact (mem_filter.mp (Lsub d hl)).2.1
          · exact (mem_filter.mp (Rsub d hr)).2.1
          · exact (mem_filter.mp (Usub d hu)).2.1
        rw [hd] at hdc
        subst d
        tauto
      · intro hx
        apply Finset.mem_biUnion.mpr
        exact ⟨c,mem_univ _,by rcases hx with hx|(hx|hx) <;> simp [hx]⟩
    have hPart (c : OverlapComponents p q) (j : Fin 3) :
        Q ∩ pieceSet p q u v c j = (![Ls c,Rs c,Us c] : Fin 3 → Finset (L ⊕ R)) j := by
      ext x
      rw [mem_inter]
      constructor
      · rintro ⟨hQ,hp⟩
        have hc := (mem_filter.mp hp).2.2
        rcases (hMem x c j hp).mp hQ with hx | hx | hx
        · have hs := (mem_filter.mp (Lsub c hx)).2.2
          rw [hs] at hc
          subst j
          exact hx
        · have hs := (mem_filter.mp (Rsub c hx)).2.2
          rw [hs] at hc
          subst j
          exact hx
        · have hs := (mem_filter.mp (Usub c hx)).2.2
          rw [hs] at hc
          subst j
          exact hx
      · intro hx
        have H' (h' : x ∈ Ls c ∨ x ∈ Rs c ∨ x ∈ Us c) :
            x ∈ Q := by
          apply Finset.mem_biUnion.mpr
          exact ⟨c,mem_univ _,by rcases h' with h'|(h'|h') <;> simp [h']⟩
        fin_cases j
        · exact ⟨H' (Or.inl hx),Lsub c hx⟩
        · exact ⟨H' (Or.inr (Or.inl hx)),Rsub c hx⟩
        · exact ⟨H' (Or.inr (Or.inr hx)),Usub c hx⟩
    have hEven' (c : OverlapComponents p q) :
        (Q.filter (overlapComponent p q · = c)).card % 2 = 0 := by
      rw [card_split p q u v Q, hPart c 0, hPart c 1, hPart c 2]
      exact hEven c
    obtain ⟨H,hH⟩ := (incidence_indicator_iff (leftEndpoint p) (rightEndpoint q) Q).mpr hEven'
    have hQ : rowSelection p q H = Q := by
      unfold rowSelection
      rw [hH]
      ext x
      simp [selected,indicator]
    refine ⟨H,fun c => ?_⟩
    rw [effectAt,hQ,hPart c 0,hPart c 1]
    exact (hZ c).symm

end
end TIR2.CP07.V96
