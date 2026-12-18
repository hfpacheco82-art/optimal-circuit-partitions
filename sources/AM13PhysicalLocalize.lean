import AM13ArticleMain
import AM13ArticleSpectrum

open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11
open TIR2.V87.AM13 TIR2.V80 TIR2.V88.Separators TIR2.CP07.V96

namespace TIR2.AM13
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

theorem marked_positive_of_new_pass (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (b : I) (same : rc r b = lc r none)
    (hbal : Fintype.card {i // keepR r i = true} = (marked r).card + 1)
    (hdiff : m b ≠ canonMask (.none : Option V)) :
    0 < (marked r).card := by
  classical
  by_contra! h
  have E : (marked r).card = 0 := by omega
  have B : keepR r b = true := (keepR_true ..).mpr same
  have sub : ∀ j : {i // keepR r i = true}, j.val = b := by
    let eqv := Fintype.equivOfCardEq (α := {i // keepR r i = true}) (β := Fin 1) (by simp [hbal,E])
    intro j
    have H := eqv.injective (Subsingleton.elim (eqv j) (eqv ⟨b,B⟩))
    exact congrArg Subtype.val H
  apply hdiff
  funext x
  have hb := picked_onlyStars r m own ⟨b,B⟩ x
    (by intro hx; have H := Finset.card_pos.mpr ⟨x,hx⟩; omega)
  have he := sub ⟨r (x,3),(picked_iff r (x,3)).mpr (Or.inr rfl)⟩
  have hz := (mem_toPointSet _ _ _).mp ((own b (x,3)).mpr he)
  change selected (m b x) 3 = true at hz
  have hs : (m b x).2.2.2 = true := by exact hz
  rw [hb,hs]
  rfl

theorem article_passage_localization (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) (b : I)
    (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hhalves : ∀ i, halfAt L s e (m i) = halfAt L t e (m i))
    (hcard : Fintype.card I = Fintype.card V + 1) :
    let k := (marked r).card
    rc r b = lc r none ∧
    Fintype.card {i : I // keepR r i = true} = k + 1 ∧
    (∀ i : {i : I // keepR r i = true}, minimal L (m i.val) ∧ OnlyStars (marked r) (m i.val) ∧
      ∀ v, m i.val ≠ singleTrio v) ∧
    (∀ p : PhysicalOcc (marked r), ∃! i : {i : I // keepR r i = true}, p.val ∈ toPointSet (m i.val)) ∧
    (m b ≠ canonMask (.none : Option V) → 0 < k) ∧
    (∃ h : ℕ, CP07V98.radius (AM11.V98.fromOwners canonOwn none (canon_surj s))
      (AM11.V98.fromOwners r b (alt_surj r m own (fun i => (hm i).1))) = ((k + 2*h : ℕ) : ℝ)) := by
  classical
  have hs : s ∈ G.ends e := by simp [hend]
  have ht : t ∈ G.ends e := by simp [hend]
  have maxTwo z hz hzs hzt := (arbitrary_labelling_optimum L e st hend bc).1 z hz hzs hzt
  have hh : Fintype.card (Option V) = Fintype.card I := by simpa using hcard.symm
  obtain ⟨same,bal⟩ := pass_balance_two L r m own e s t hs ht b
    (arbitrary_canonical_open_circuit L e st hend bc) hm hport hhalves hh (by
      intro z hz hzs hzt
      simpa using maxTwo z hz hzs hzt)
  have Hbal : Fintype.card {i : I // keepR r i = true} = (marked r).card + 1 := by
    have H := (bal (lc r none)).2
    rw [selected_left_card r] at H
    simpa only [Fintype.card_subtype,AM11.V98.rights,keepR_true,rc,overlapComponent,
      leftEndpoint,rightEndpoint,ovL,ovR] using H.symm
  exact ⟨same,Hbal,fun i => ⟨closeMinimal L e st hend _ (hm i.val) (hhalves i.val),
    picked_onlyStars r m own i,picked_noTrio r m own i⟩,picked_cover r m own,
    marked_positive_of_new_pass r m own b same Hbal,
    radius_decomp r s b (alt_surj r m own (fun i => (hm i).1)) same (fun c => (bal c).1)⟩

theorem small_radius_marked_cases {k h : ℕ} (hk : 0 < k)
    (hr : k + 2*h = 1 ∨ k + 2*h = 3) : k = 1 ∨ k = 3 := by
  omega

#print axioms small_radius_marked_cases
#print axioms marked_positive_of_new_pass
#print axioms article_passage_localization
end TIR2.AM13
