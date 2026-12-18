import AM13ColourLocalize
import AM11V99Radius

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V96

namespace TIR2.CP07.V99.AM11
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

section
variable (r : Pt V → I)
variable (m : I → V → Mask)
variable (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)

include own in
theorem pass_balance_two (e : E) (s t : V) (hs : s ∈ G.ends e) (ht : t ∈ G.ends e) (b : I)
    (hc : ∀ j, _root_.M08.V85.Circuit (openSig L e) (toPointSet (canonMask j)))
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hhalves : ∀ i, halfAt L s e (m i) = halfAt L t e (m i))
    (hcI : Fintype.card (Option V) = Fintype.card I)
    (hmax : ∀ (z : TIR2.M08.V88.LCols (openSig L e) → ℝ),
      TIR2.M08.V88.LiteralFeasible (openSig L e) z →
      (∑ c, z c * (if (∑ p ∈ c.val, halfSig L s e p) = 1 then 1 else 0)) = 1 →
      (∑ c, z c * (if (∑ p ∈ c.val, halfSig L t e p) = 1 then 1 else 0)) = 1 →
      (∑ c, z c) ≤ (Fintype.card (Option V) : ℝ)) :
    rc r b = lc r .none ∧ ∀ c : Overlap r,
      (componentCounts canonOwn r none b c).left = (componentCounts canonOwn r none b c).right ∧
      (AM11.V98.lefts canonOwn r c).card = (AM11.V98.rights canonOwn r c).card := by
  classical
  let C (a : Option V) : TIR2.M08.V88.LCols (openSig L e) := ⟨toPointSet (canonMask a),hc a⟩
  let D (i : I) : TIR2.M08.V88.LCols (openSig L e) := ⟨toPointSet (m i),hm i⟩
  have P (a : Option V) : halfAt L s e (canonMask a) = if a = none then 1 else 0 := by
    cases a with
    | none => exact halfAt_stars L s e hs
    | some v => simpa [canonMask,partitionCols] using halfAt_trio L s e v
  have FL (a : Option V) : (Finset.univ.filter (fun p => canonOwn p = a)) = (C a).val := by
    ext p; simp [C,canon_spec]
  have FR (i : I) : (Finset.univ.filter (fun p => r p = i)) = (D i).val := by
    ext p; simp [D,own]
  let selL (c : Overlap r) (a : Option V) : Bool := decide (lc r a = c)
  let selR (c : Overlap r) (i : I) : Bool := decide (rc r i = c)
  have halign (c : Overlap r) (p : Pt V) :
      selL c (canonOwn p) = selR c (r p) := by simp [selL,selR,aligned r p]
  have same (c : Overlap r) : selL c none = selR c b :=
    CP07V98.passages_same_component canonOwn r (selL c) (selR c) (halign c)
      none b (halfSig L s e)
      (fun a => by rw [FL]; exact P a) (fun i => by rw [FR]; exact hport i)
  have Hsame : rc r b = lc r none := by
    have H := same (lc r none)
    simpa [selL,selR] using H.symm
  refine ⟨Hsame,fun c => ?_⟩
  let flag (v : V) (u : TIR2.M08.V88.LCols (openSig L e)) : ℝ :=
    if (∑ p ∈ u.val, halfSig L v e p) = 1 then 1 else 0
  have P' (a : Option V) : halfAt L t e (canonMask a) = if a = none then 1 else 0 := by
    cases a with
    | none => exact halfAt_stars L t e ht
    | some v => simpa [canonMask,partitionCols] using halfAt_trio L t e v
  have hL (v : V) (hv : ∀ a : Option V, halfAt L v e (canonMask a) = if a = none then 1 else 0)
      (a : Option V) : flag v (C a) = if a = none then 1 else 0 := by
    change (if halfAt L v e (canonMask a) = 1 then (1:ℝ) else 0) = _
    rw [hv]; split <;> simp
  have hR (v : V) (hv : ∀ i : I, halfAt L v e (m i) = if i = b then 1 else 0)
      (i : I) : flag v (D i) = if i = b then 1 else 0 := by
    change (if halfAt L v e (m i) = 1 then (1:ℝ) else 0) = _
    rw [hv]; split <;> simp
  have R' (i : I) : halfAt L t e (m i) = if i = b then 1 else 0 :=
    (hhalves i).symm.trans (hport i)
  obtain ⟨z,hz,hval,hzsum⟩ := CP07V98.literal_switch_feasible canonOwn r (selL c) (selR c)
    (openSig L e) (halign c) C D canon_spec own
  obtain ⟨w,hw,hwval,hwsum⟩ := CP07V98.literal_switch_feasible r canonOwn (selR c) (selL c)
    (openSig L e) (fun p => (halign c p).symm) D C own canon_spec
  have hzflag (v : V) (L' : ∀ a, flag v (C a) = if a = none then 1 else 0)
      (R' : ∀ i, flag v (D i) = if i = b then 1 else 0) : (∑ q, z q * flag v q) = 1 := by
    rw [hzsum (flag v)]
    simp_rw [L',R',CP07V98.subtype_single_indicator,same c]
    cases selR c b <;> norm_num
  have hwflag (v : V) (L' : ∀ a, flag v (C a) = if a = none then 1 else 0)
      (R' : ∀ i, flag v (D i) = if i = b then 1 else 0) : (∑ q, w q * flag v q) = 1 := by
    rw [hwsum (flag v)]
    simp_rw [L',R',CP07V98.subtype_single_indicator,same c]
    cases selR c b <;> norm_num
  have Z := hmax z hz (hzflag s (hL s P) (hR s hport)) (hzflag t (hL t P') (hR t R'))
  have W := hmax w hw (hwflag s (hL s P) (hR s hport)) (hwflag t (hL t P') (hR t R'))
  rw [hval] at Z
  rw [hwval] at W
  have Z' : Fintype.card (CP07V98.SwitchIndex (selL c) (selR c)) ≤ Fintype.card (Option V) := by exact_mod_cast Z
  have W' : Fintype.card (CP07V98.SwitchIndex (selR c) (selL c)) ≤ Fintype.card (Option V) := by exact_mod_cast W
  have p := CP07V98.bool_parts (selL c)
  have q := CP07V98.bool_parts (selR c)
  simp only [CP07V98.SwitchIndex,Fintype.card_sum] at Z' W'
  have H : Fintype.card {a // selL c a = true} = Fintype.card {i // selR c i = true} := by omega
  have H' : (AM11.V98.lefts canonOwn r c).card = (AM11.V98.rights canonOwn r c).card := by
    simpa only [Fintype.card_subtype,AM11.V98.lefts,AM11.V98.rights,selL,selR,decide_eq_true_eq,
      lc,rc,overlapComponent,leftEndpoint,rightEndpoint,ovL,ovR] using H
  refine ⟨?_,H'⟩
  rw [AM11.V98.count_left,AM11.V98.count_right,H']
  change _ - (if lc r none = c then 1 else 0) = _ - (if rc r b = c then 1 else 0)
  rw [Hsame]

theorem no_radius_one_or_three_structural_two (conn : DeleteConnected G)
    (e : E) (s t : V) (st : s ≠ t) (hend : G.ends e = {s,t}) (b : I)
    (hc : ∀ j, _root_.M08.V85.Circuit (openSig L e) (toPointSet (canonMask j)))
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hhalves : ∀ i, halfAt L s e (m i) = halfAt L t e (m i))
    (hcard : Fintype.card (Option V) = Fintype.card I)
    (hmax : ∀ (z : TIR2.M08.V88.LCols (openSig L e) → ℝ),
      TIR2.M08.V88.LiteralFeasible (openSig L e) z →
      (∑ c, z c * (if (∑ p ∈ c.val, halfSig L s e p) = 1 then 1 else 0)) = 1 →
      (∑ c, z c * (if (∑ p ∈ c.val, halfSig L t e p) = 1 then 1 else 0)) = 1 →
      (∑ c, z c) ≤ (Fintype.card (Option V) : ℝ))
    :
    let radius := CP07V98.radius (AM11.V98.fromOwners canonOwn none (canon_surj s))
      (AM11.V98.fromOwners r b (alt_surj r m own (fun i => (hm i).1)))
    radius ≠ 1 ∧ radius ≠ 3 := by
  classical
  have hs : s ∈ G.ends e := by simp [hend]
  have ht : t ∈ G.ends e := by simp [hend]
  have hmc (a : Option V) : minimal L (canonMask a) := by
    apply closeMinimal L e st hend _ (hc a)
    cases a with
    | none => exact (halfAt_stars L s e hs).trans (halfAt_stars L t e ht).symm
    | some v => exact (halfAt_trio L s e v).trans (halfAt_trio L t e v).symm
  have hmm (i : I) : minimal L (m i) := closeMinimal L e st hend _ (hm i) (hhalves i)
  have ⟨same,bal⟩ := pass_balance_two L r m own e s t hs ht b hc hm hport hhalves hcard hmax
  have Hbal : Fintype.card {i : I // keepR r i = true} = (marked r).card + 1 := by
    have H := (bal (lc r none)).2
    rw [selected_left_card r] at H
    simpa only [Fintype.card_subtype,AM11.V98.rights,keepR_true,rc,overlapComponent,
      leftEndpoint,rightEndpoint,ovL,ovR] using H.symm
  have not1 : (marked r).card ≠ 1 := by
    by_cases hdiff : m b = fun _ => TIR2.Amigo05.V70.starMask
    · have eqMask : m b = canonMask (.none : Option V) := hdiff
      have owners (p : Pt V) : canonOwn p = (none : Option V) ↔ r p = b := by
        rw [← canon_spec,← own,eqMask]
      have empty : marked r = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨v,hv⟩
        exact shared_isolated r none b owners (.some v) (by simp)
          (same.trans ((mem_marked r v).mp hv).symm)
      simp [empty]
    · exact one_marked_impossible L r m own hmm conn hmc
        ⟨b,(keepR_true r b).mpr same⟩ hdiff
  have not3 := three_marked_impossible_structural L r m own hmm conn Hbal
  obtain ⟨k,hk⟩ := radius_decomp r s b (alt_surj r m own (fun i => (hm i).1))
    same (fun c => (bal c).1)
  dsimp only
  rw [hk]
  constructor <;> intro H
  · have N : (marked r).card + 2*k = 1 := by exact_mod_cast H
    exact not1 (by omega)
  · have N : (marked r).card + 2*k = 3 := by exact_mod_cast H
    omega

#print axioms pass_balance_two
#print axioms no_radius_one_or_three_structural_two
end
end TIR2.CP07.V99.AM11
