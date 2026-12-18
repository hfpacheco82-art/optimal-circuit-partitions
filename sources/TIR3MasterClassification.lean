import AM13SelectedFamily
import TIR3MasterEquality
import TIR3MasterRestriction
import TIR3ClassificationBaseUnconditional
import TIR3OriginalResiduals
import TIR3OriginalClosedRigidity
import TIR3ExactResidual
import TIR3SplitFrame
import TIR3SeparatorSides
import AM13PhysicalLocalize
import AM13ColourLocalize

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.SplitFrame TIR3.NumberingRoundtrip TIR2.AM13.Tree
open TIR3.PhysicalPalettePaths TIR3.TricolourGraph TIR2.AM13.Colour

open _root_.AM11.V98

open _root_.AM11.V98 TIR2.M08.V88
open scoped symmDiff

namespace TIR3.MasterClassification
open TIR3.MasterRestriction TIR3.MasterEquality
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

noncomputable instance eligibleDec (e : E) : DecidablePred (Eligible (G := G) e) := Classical.decPred _
abbrev EdgeIndex (e : E) := {i : E // Eligible (G := G) e i}

theorem empty_to_partition {U : Type*} [Fintype U] [DecidableEq U]
    (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) (b : I)
    (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (M : SplitSpec (I := U) (Adjacent G)) (B : SideLabels M)
    (noOpen : ∀ i, ¬ Ends (M := M) s t i) (x : Copy B)
    (hRange : Set.range m = Set.range (canonMask (V := V))) :
    fromOwners r b (alt_surj r m own (fun i => (hm i).1)) =
      physicalPartition M B (fromLabelling L) netSym netIrr
        (cubic_numbering (fromLabelling L)) bc (⟨st,e,hend⟩) noOpen x ∅ := by
  classical
  apply partition_ext
  rw [empty_is_canonical]
  have hr (i : I) : fibres r i = points (m i) := by
    ext p
    rw [mem_fibres,points_agree,own]
  have hne (i : I) (v : V) (hi : m i = singleTrio v) : i ≠ b := by
    intro eq
    have H := hport i
    rw [if_pos eq,hi,halfAt_trio] at H
    exact zero_ne_one H
  have hs : s ∈ G.ends e := by simp [hend]
  have hnone (i : I) (hi : m i = canonMask (.none : Option V)) : i = b := by
    by_contra hn
    have H := hport i
    rw [if_neg hn,hi] at H
    change halfAt L s e (fun _ => starMask) = 0 at H
    rw [halfAt_stars L s e hs] at H
    exact one_ne_zero H
  ext C
  simp only [fromOwners,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
    Function.Embedding.coeFn_mk,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,hC⟩
    obtain ⟨(_|v),hv⟩ := (Set.ext_iff.mp hRange (m i)).mp ⟨i,rfl⟩
    · exact (hi (hnone i hv.symm)).elim
    · exact ⟨v,(congrArg points hv).trans ((hr i).symm.trans hC)⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨i,hi⟩ := (Set.ext_iff.mp hRange (canonMask (some v))).mpr ⟨some v,rfl⟩
    exact ⟨i,hne i v hi,(hr i).trans (congrArg points hi)⟩

/-- Admissible optima are literal exact circuit covers with one two-terminal
passage and n+1 circuits. The opening and labelling are fixed. -/
def Admissible (e : E) (s t : V) (Q : CP07V98.Partition (V × Fin 4)) : Prop :=
  ∃ (r : Pt V → Fin (Fintype.card V + 1)) (m : Fin (Fintype.card V + 1) → V → Mask)
    (b : Fin (Fintype.card V + 1))
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i))),
    (∀ i, halfAt L s e (m i) = if i = b then 1 else 0) ∧
    (∀ i, halfAt L s e (m i) = halfAt L t e (m i)) ∧
    Q = fromOwners r b (alt_surj r m own (fun i => (hm i).1))

theorem constructed_admissible (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G))
    {U : Type*} [Fintype U] [DecidableEq U]
    (M : SplitSpec (I := U) (Adjacent G)) (B : SideLabels M)
    (noOpen : ∀ i, ¬ Ends (M := M) s t i) (x y : Copy B)
    (hx : x.orig = s) (hy : y.orig = t) (hxy : x.bits = y.bits)
    (A : Finset U) :
    Admissible L e s t (physicalPartition M B (fromLabelling L) netSym netIrr
      (cubic_numbering (fromLabelling L)) bc (⟨st,e,hend⟩) noOpen x A) := by
  classical
  let N := fromLabelling L
  let sym := netSym (G := G)
  let irr := netIrr (G := G)
  have hs : Adjacent G s t := ⟨st,e,hend⟩
  let q := chosenOwner M B N sym irr A
  let c := cell M B A x
  let D : SelectIndex M B A → V → Mask := allColumn N sym
  obtain ⟨col,_,hf,_,_,_,_,_,_⟩ :=
    splitLiteral_optimum N M B st hend bc noOpen x y hx hy hxy A
  have n := num_columns_after_open (L := restricted M B A) sym irr (cubic_numbering N) bc hs
    (restricted_hopen M noOpen A)
  let K := Fintype.equivOfCardEq (α := SelectIndex M B A) (β := Fin (Fintype.card V + 1))
    (n.trans (Fintype.card_fin _).symm)
  let r := K ∘ q
  let m := D ∘ K.symm
  have own (i) (p) : p ∈ toPointSet (m i) ↔ r p = i := by
    change p ∈ toPointSet (D (K.symm i)) ↔ K (q p) = i
    rw [← points_agree,← chosen_owner_fibre_masks M B N sym irr A (K.symm i),mem_fibres]
    change q p = K.symm i ↔ K (q p) = i
    exact ⟨fun h => (congrArg K h).trans (K.apply_symm_apply i),fun h => K.injective (h.trans (K.apply_symm_apply i).symm)⟩
  have hm (i) : _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)) := by
    have H := (col (K.symm i)).property
    rw [hf,chosen_owner_fibre_masks,points_agree,labelling_roundtrip] at H
    exact H
  obtain ⟨j,hj⟩ := (N.adjNbr _ _).mp hs
  obtain ⟨k,hk⟩ := (N.adjNbr _ _).mp (sym hs)
  have f₁ := lift_identifies_passage M B N sym irr noOpen A x y hx hy hxy j hj
  have f₂ := lift_identifies_passage M B N sym irr (s:=t) (t:=s)
    (fun i h => noOpen i (h.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)))
    A y x hy hx hxy.symm k hk
  rw [cell_eq_of M B A (fun i _ => congrFun hxy.symm i)] at f₂
  have ps : L.port s j = e := (port_roundtrip L s j).symm.trans (actual_port N hend hj)
  have pt : L.port t k = e := (port_roundtrip L t k).symm.trans
    (actual_port N (hend.trans (Finset.pair_comm _ _)) hk)
  have hport (i) : halfAt L s e (m i) = if i = K c then 1 else 0 := by
    rw [← ps, halfAt_port]
    change (if flagAt (allColumn N sym (K.symm i) s) j = true then 1 else 0) = _
    apply if_congr ((f₁ (K.symm i)).trans ?_) rfl rfl
    change K.symm i = c ↔ i = K c
    exact ⟨fun h => (K.apply_symm_apply i).symm.trans (congrArg K h),fun h => (congrArg K.symm h).trans (K.symm_apply_apply c)⟩
  have ht (i) : halfAt L t e (m i) = halfAt L s e (m i) := by
    rw [hport,← pt,halfAt_port]
    change (if flagAt (allColumn N sym (K.symm i) t) k = true then 1 else 0) = _
    apply if_congr ((f₂ (K.symm i)).trans ?_) rfl rfl
    change K.symm i = c ↔ i = K c
    exact ⟨fun h => (K.apply_symm_apply i).symm.trans (congrArg K h),fun h => (congrArg K.symm h).trans (K.symm_apply_apply c)⟩
  refine ⟨r,m,K c,own,hm,hport,fun i => (ht i).symm,?_⟩
  have range : Set.range m = Set.range D := by
    ext d
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨K.symm i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨K i,by simp [m]⟩
  exact (range_to_partition L e s t st hend bc (K c) r m own hm hport M B noOpen x y hx hy hxy A range).symm

theorem article_classification (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) :
    ∃ (M : SplitSpec (I := EdgeIndex (G := G) e) (Adjacent G)) (B : SideLabels M)
      (x : Copy B) (noOpen : ∀ i, ¬ Ends (M := M) s t i),
      (∀ i : EdgeIndex (G := G) e, G.ends i.val = {M.left i,M.right i}) ∧
      let P := physicalPartition M B (fromLabelling L) netSym netIrr
        (cubic_numbering (fromLabelling L)) bc (⟨st,e,hend⟩) noOpen x
      (∀ A, Admissible L e s t (P A)) ∧
      (∀ Q, Admissible L e s t Q → ∃! A, P A = Q) ∧
      (∀ A C, CP07V98.radius (P A) (P C) = (2 * (A ∆ C).card : ℝ)) := by
  classical
  let D := Eligible (G := G) e
  let N := fromLabelling L
  let f : EdgeIndex (G := G) e ↪ E := Function.Embedding.subtype D
  obtain ⟨M,ends⟩ := splitSpec_of_edges N bc f (fun i => i.property.2)
  let B := labels M (netSym (G := G)) (cubic_numbering N) bc
  have noOpen : ∀ i, ¬ Ends (M:=M) s t i := by
    intro i H
    apply i.property.1
    apply G.simple
    change G.ends (f i) = G.ends e
    rcases H with ⟨hs',ht'⟩|⟨hs',ht'⟩
    · rw [ends,← hs',← ht',hend]
    · rw [ends,← hs',← ht',hend,Finset.pair_comm]
  have hs : Adjacent G s t := ⟨st,e,hend⟩
  obtain ⟨x,y,hx,hy,hxy,_,hrad,_,_,_,hinj⟩ :=
    geometry_of_opening M B N netSym netIrr (cubic_numbering N) bc hs noOpen
  let P := physicalPartition M B N netSym netIrr (cubic_numbering N) bc hs noOpen x
  refine ⟨M,B,x,noOpen,ends,?_,?_,hrad⟩
  · intro A
    exact constructed_admissible L e s t st hend bc M B noOpen x y hx hy hxy A
  · intro Q hQ
    obtain ⟨r,m,b,own,hm,hport,hhalves,rfl⟩ := hQ
    have card : Fintype.card (Fin (Fintype.card V + 1)) = Fintype.card V + 1 := Fintype.card_fin _
    have h := TIR3.ClassificationBaseUnconditional.empty_or_at_least_two L e s t st hend bc b r m own hm hport hhalves card
    by_cases hz : (marked r).card = 0
    · exact ⟨∅,(empty_to_partition L e s t st hend bc b r m own hm hport M B noOpen x (h.1 hz)).symm,
        fun A hA => hinj (hA.trans (empty_to_partition L e s t st hend bc b r m own hm hport M B noOpen x (h.1 hz)))⟩
    · have hpos : 2 ≤ (marked r).card := by have H := h.2; omega
      obtain ⟨A,hA⟩ :=
        article_restrict_reconstruction L e s t st hend bc b r m own hm hport hhalves card hpos f M B ends
          (fun i hi => ⟨⟨i,hi⟩,rfl⟩) noOpen
      have eq := range_to_partition L e s t st hend bc b r m own hm hport M B noOpen x y hx hy hxy A hA
      exact ⟨A,eq.symm,fun C hC => hinj (hC.trans eq)⟩

theorem article_exact_count_and_metric (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) :
    ∃ F : Finset (EdgeIndex (G := G) e) ≃ {Q // Admissible L e s t Q},
      Nat.card {Q // Admissible L e s t Q} = 2 ^ Fintype.card (EdgeIndex (G := G) e) ∧
      ∀ A C, CP07V98.radius (F A).val (F C).val = (2 * (A ∆ C).card : ℝ) := by
  classical
  obtain ⟨M,B,x,noOpen,ends,valid,hall,hrad⟩ := article_classification L e s t st hend bc
  let P := physicalPartition M B (fromLabelling L) netSym netIrr
    (cubic_numbering (fromLabelling L)) bc (⟨st,e,hend⟩) noOpen x
  let f (A : Finset (EdgeIndex (G := G) e)) : {Q // Admissible L e s t Q} := ⟨P A,valid A⟩
  have hb : Function.Bijective f := by
    constructor
    · intro A C H
      obtain ⟨_,_,hu⟩ := hall (P A) (valid A)
      exact (hu A rfl).trans (hu C (congrArg Subtype.val H).symm).symm
    · rintro ⟨Q,hQ⟩
      obtain ⟨A,hA,_⟩ := hall Q hQ
      exact ⟨A,Subtype.ext hA⟩
  let F := Equiv.ofBijective f hb
  refine ⟨F,?_,hrad⟩
  rw [← Nat.card_congr F, Nat.card_eq_fintype_card, Fintype.card_finset]


end TIR3.MasterClassification

#print axioms TIR3.MasterClassification.article_classification

#print axioms TIR3.MasterClassification.constructed_admissible

#print axioms TIR3.MasterClassification.article_exact_count_and_metric
