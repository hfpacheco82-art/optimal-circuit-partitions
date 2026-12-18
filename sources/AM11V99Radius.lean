import AM11V99Obstructions
import AM11V98OverlapCounts
import AM11V98MetricBridge

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V96

namespace TIR2.CP07.V99.AM11
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

theorem canon_surj (s : V) : Function.Surjective (canonOwn (V:=V)) := by
  rintro (_|v)
  · exact ⟨(s,3),by simp [canonOwn,TIR2.Amigo05.V70.owner]⟩
  · exact ⟨(v,0),by simp [canonOwn,TIR2.Amigo05.V70.owner]⟩

theorem alt_surj (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hne : ∀ i, (toPointSet (m i)).Nonempty) : Function.Surjective r := by
  intro i
  obtain ⟨p,hp⟩ := hne i
  exact ⟨p,(own i p).mp hp⟩

section
variable (r : Pt V → I)
variable (m : I → V → Mask)
variable (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)

abbrev Overlap (r : Pt V → I) := OverlapComponents (canonOwn (V:=V)) r

include own in
theorem pass_balance (e : E) (s : V) (hs : s ∈ G.ends e) (b : I)
    (hc : ∀ j, _root_.M08.V85.Circuit (openSig L e) (toPointSet (canonMask j)))
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hcI : Fintype.card (Option V) = Fintype.card I)
    (hmax : ∀ (z : TIR2.M08.V88.LCols (openSig L e) → ℝ),
      TIR2.M08.V88.LiteralFeasible (openSig L e) z →
      (∑ c, z c * (if (∑ p ∈ c.val, halfSig L s e p) = 1 then 1 else 0)) = 1 →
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
  let flag (u : TIR2.M08.V88.LCols (openSig L e)) : ℝ :=
    if (∑ p ∈ u.val, halfSig L s e p) = 1 then 1 else 0
  have hL (a : Option V) : flag (C a) = if a = none then 1 else 0 := by
    change (if halfAt L s e (canonMask a) = 1 then (1:ℝ) else 0) = _
    rw [P]; split <;> simp
  have hR (i : I) : flag (D i) = if i = b then 1 else 0 := by
    change (if halfAt L s e (m i) = 1 then (1:ℝ) else 0) = _
    rw [hport]; split <;> simp
  have H := CP07V98.literal_component_balance canonOwn r (selL c) (selR c)
    (openSig L e) (halign c) C D canon_spec own hcI none b (same c) flag hL hR hmax
  have H' : (AM11.V98.lefts canonOwn r c).card = (AM11.V98.rights canonOwn r c).card := by
    simpa only [Fintype.card_subtype,AM11.V98.lefts,AM11.V98.rights,selL,selR,decide_eq_true_eq,
      lc,rc,overlapComponent,leftEndpoint,rightEndpoint,ovL,ovR] using H
  refine ⟨?_,H'⟩
  rw [AM11.V98.count_left,AM11.V98.count_right,H']
  change _ - (if lc r none = c then 1 else 0) = _ - (if rc r b = c then 1 else 0)
  rw [Hsame]

theorem selected_left_card :
    (AM11.V98.lefts canonOwn r (lc r none)).card = (marked r).card + 1 := by
  classical
  have H := canonical_selected_card r
  simpa only [Fintype.card_subtype,AM11.V98.lefts,keepL_true,lc,overlapComponent,
    leftEndpoint,rightEndpoint,ovL,ovR] using H

theorem radius_decomp (s : V) (b : I) (hs : Function.Surjective r)
    (same : rc r b = lc r none)
    (bal : ∀ c : Overlap r,
      (componentCounts canonOwn r none b c).left = (componentCounts canonOwn r none b c).right) :
    ∃ k : ℕ, CP07V98.radius (AM11.V98.fromOwners canonOwn none (canon_surj s))
      (AM11.V98.fromOwners r b hs) = (((marked r).card + 2*k : ℕ) : ℝ) := by
  classical
  let C : Overlap r := lc r none
  let F : Overlap r → ℕ := AM11.V98.cap canonOwn r none b
  let T : Finset (Overlap r) := Finset.univ.erase C
  have hf (c : Overlap r) :
      (componentCounts canonOwn r none b c).free = true ↔ c = C := by
    rw [AM11.V98.count_free]
    change lc r none = c ∨ rc r b = c ↔ c = C
    rw [same,or_self_iff]
    exact eq_comm
  have hC : F C = (marked r).card := by
    unfold F AM11.V98.cap ComponentCounts.A
    rw [if_pos ((hf C).mpr rfl), AM11.V98.count_left, selected_left_card r]
    change (marked r).card + 1 - (if C = C then 1 else 0) = (marked r).card
    simp
  have hOther (c : Overlap r) (hc : c ∈ T) :
      F c = 2 * ((componentCounts canonOwn r none b c).left / 2) := by
    have hne := (Finset.mem_erase.mp hc).1
    unfold F AM11.V98.cap ComponentCounts.A
    rw [if_neg (fun hh => hne ((hf c).mp hh))]
    rfl
  let k := ∑ c ∈ T, (componentCounts canonOwn r none b c).left / 2
  refine ⟨k,?_⟩
  rw [AM11.V98.balanced_radius_fromOwners canonOwn r none b (canon_surj s) hs bal]
  have SS : (∑ c, F c) = (marked r).card + 2*k := by
    have hsum : (∑ c ∈ T, F c) = 2*k := by
      unfold k
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hOther
    have HH := Finset.sum_erase_add (s := (Finset.univ : Finset (Overlap r))) F (Finset.mem_univ C)
    change (∑ c ∈ T, F c) + F C = ∑ c, F c at HH
    rw [hsum,hC] at HH
    omega
  exact_mod_cast SS

/-- Literal physical obstruction, in the original comparison contract.
No model admission, catalogue membership, component balance, selected
cardinality, switch admissibility, or radius formula is an input. -/
theorem no_radius_one_or_three (conn : DeleteConnected G)
    (e : E) (s t : V) (st : s ≠ t) (hend : G.ends e = {s,t}) (b : I)
    (hc : ∀ j, _root_.M08.V85.Circuit (openSig L e) (toPointSet (canonMask j)))
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hhalves : ∀ i, halfAt L s e (m i) = halfAt L t e (m i))
    (hcard : Fintype.card (Option V) = Fintype.card I)
    (hmax : ∀ (z : TIR2.M08.V88.LCols (openSig L e) → ℝ),
      TIR2.M08.V88.LiteralFeasible (openSig L e) z →
      (∑ c, z c * (if (∑ p ∈ c.val, halfSig L s e p) = 1 then 1 else 0)) = 1 →
      (∑ c, z c) ≤ (Fintype.card (Option V) : ℝ))
    (hdiff : m b ≠ fun _ => TIR2.Amigo05.V70.starMask) :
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
  have ⟨same,bal⟩ := pass_balance L r m own e s hs b hc hm hport hcard hmax
  have Hbal : Fintype.card {i : I // keepR r i = true} = (marked r).card + 1 := by
    have H := (bal (lc r none)).2
    rw [selected_left_card r] at H
    simpa only [Fintype.card_subtype,AM11.V98.rights,keepR_true,rc,overlapComponent,
      leftEndpoint,rightEndpoint,ovL,ovR] using H.symm
  have not1 := one_marked_impossible L r m own hmm conn hmc
    ⟨b,(keepR_true r b).mpr same⟩ hdiff
  have not3 := three_marked_impossible L r m own hmm conn Hbal
  obtain ⟨k,hk⟩ := radius_decomp r s b (alt_surj r m own (fun i => (hm i).1))
    same (fun c => (bal c).1)
  dsimp only
  rw [hk]
  constructor <;> intro H
  · have N : (marked r).card + 2*k = 1 := by exact_mod_cast H
    exact not1 (by omega)
  · have N : (marked r).card + 2*k = 3 := by exact_mod_cast H
    omega

#print axioms pass_balance
#print axioms radius_decomp
#print axioms no_radius_one_or_three
end
end TIR2.CP07.V99.AM11
