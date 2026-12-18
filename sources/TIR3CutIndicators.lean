import TIR3RemainderUniqueness

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.NumberingRoundtrip
open TIR2.CP07.V99 TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR3.RemainderUniqueness
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening TIR2.M08.V88

namespace TIR3.CutIndicators
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M) (L : Labelling G)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

def occurs (A : J → Prop) [DecidablePred A] (D : Finset (V × Fin 4)) : Prop :=
  ∃ k : AllIndex (restrictLabels M S A),
    toPointSet (allColumn (fromLabelling L) (netSym (G := G)) k) = D

def occursUnit (A : J → Prop) [DecidablePred A] (D : Finset (V × Fin 4)) : Prop :=
  ∃ k : PieceIndex (restrictLabels M S A),
    toPointSet (allColumn (fromLabelling L) (netSym (G := G)) (.inl k)) = D

theorem unit_inl (A : J → Prop) [DecidablePred A] (k : PieceIndex (restrictLabels M S A)) :
    Unit (toPointSet (allColumn (fromLabelling L) (netSym (G := G)) (.inl k))) := by
  classical
  intro u
  let B := restrictLabels M S A
  let N := fromLabelling L
  have E (a b : Bool) (c : Bool) :
      2 ≤ a.toNat+b.toNat+c.toNat → ∀ j l : Fin 4, selected (buildMask a b c) j = true →
        selected (buildMask a b c) l = true → j = l :=
    (by decide : ∀ a b c : Bool, 2 ≤ a.toNat+b.toNat+c.toNat → ∀ j l : Fin 4, selected (buildMask a b c) j = true →
      selected (buildMask a b c) l = true → j = l) a b c
  apply Finset.card_le_one.mpr
  rintro ⟨v,j⟩ hj ⟨v',l⟩ hl
  obtain ⟨mj,ev⟩ := Finset.mem_filter.mp hj
  obtain ⟨ml,ew⟩ := Finset.mem_filter.mp hl
  change v = u at ev; change v' = u at ew
  subst v; subst v'
  rw [mem_toPointSet] at mj ml
  change selected (pieceMask N B k.val u) j = true at mj
  change selected (pieceMask N B k.val u) l = true at ml
  by_cases h : ∃ x : Copy B, x.orig = u ∧ x.bits = k.val
  · obtain ⟨x,rfl,hx⟩ := h
    rw [pieceMask_present N k.val x hx] at mj ml
    have H : 2 ≤ (decide (colAt N x 0)).toNat + (decide (colAt N x 1)).toNat +
        (decide (colAt N x 2)).toNat := by
      by_cases paired : ∃ i, Endpoint (restrictSpec M A) i x.orig
      · obtain ⟨i,hi⟩ := paired
        obtain ⟨p,a,b,hpa,hpb,hab,hcol,hp,ha,hb⟩ :=
          colAt_endpoint N (netIrr (G := G)) (netSym (G := G)) x i hi
        have eq (j : Fin 3) : decide (colAt N x j) = decide (j = p ∨ j = a) := by simp [hcol]
        simp only [eq]
        fin_cases p <;> fin_cases a <;> simp_all
      · have C := colAt_unselected N x (fun i hi => paired ⟨i,hi⟩)
        simp [C]
    exact congrArg (Prod.mk _) (E _ _ _ H j l mj ml)
  · rw [pieceMask_absent N k.val u h] at mj
    exact ((by decide : ∀ j : Fin 4, selected zeroMask j ≠ true) j mj).elim

theorem residual_not_unit (a : J) : ¬ Unit (TIR3.NonunitaryMasks.residual M L a) := by
  intro h
  let v := M.left a
  have ep : Endpoint M a v := .inl rfl
  let j := spliceIdx (fromLabelling L) (netSym (G := G)) a v ep
  have m (k : Fin 4) (hk : k = 3 ∨ k = j.castSucc) :
      (v,k) ∈ atVertex (TIR3.NonunitaryMasks.residual M L a) v :=
    Finset.mem_filter.mpr ⟨(TIR3.NonunitaryMasks.residual_mem M L a v k).mpr ⟨ep,hk⟩,rfl⟩
  have eq := Finset.card_le_one.mp (h v) _ (m 3 (.inl rfl)) _ (m j.castSucc (.inr rfl))
  exact (by decide : ∀ j : Fin 3, (3 : Fin 4) ≠ j.castSucc) j (congrArg Prod.snd eq)

theorem trio_not_unit (v : V) : ¬ Unit (toPointSet (singleTrio v)) := by
  intro h
  have H (j : Fin 4) (n : j ≠ 3) : (v,j) ∈ atVertex (toPointSet (singleTrio v)) v :=
    Finset.mem_filter.mpr ⟨(TIR3.NonunitaryMasks.trio_points v v j).mpr ⟨rfl,n⟩,rfl⟩
  have eq := Finset.card_le_one.mp (h v) _ (H 0 (by decide)) _ (H 1 (by decide))
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.snd eq)

theorem occurs_shapes (A : J → Prop) [DecidablePred A] {D : Finset (V × Fin 4)} (h : occurs M S L A D) :
    occursUnit M S L A D ∨ (∃ i, A i ∧ D = TIR3.NonunitaryMasks.residual M L i) ∨
      ∃ v, (∀ i, A i → ¬ Endpoint M i v) ∧ D = toPointSet (singleTrio v) := by
  rcases h with ⟨k,hk⟩
  rcases k with k|k
  · exact .inl ⟨k,hk⟩
  · rcases k with j|v
    · have eq := TIR3.NonunitaryMasks.residual_transport (restrictSpec M A) L M j j.val (fun _ => Iff.rfl)
      exact .inr (.inl ⟨j.val,j.property,hk.symm.trans eq⟩)
    · exact .inr (.inr ⟨v.val,fun i hi => v.property ⟨i,hi⟩,
          hk.symm.trans (congrArg toPointSet (TIR3.NonunitaryMasks.trio_mask v.val))⟩)

theorem occurs_unit_iff (A : J → Prop) [DecidablePred A] {D : Finset (V × Fin 4)} (U : Unit D) :
    occurs M S L A D ↔ occursUnit M S L A D := by
  constructor
  · intro h
    rcases occurs_shapes M S L A h with h|⟨a,_,h⟩|⟨v,_,h⟩
    · exact h
    · exact (residual_not_unit M L a (h ▸ U)).elim
    · exact (trio_not_unit v (h ▸ U)).elim
  · rintro ⟨k,hk⟩
    exact ⟨.inl k,hk⟩

noncomputable def indicator (q : E) (A : J → Prop) [DecidablePred A] (c : LCols (openSig L q)) : ℝ :=
  if occurs M S L A c.val then 1 else 0

theorem partition_optimum (A : J → Prop) [DecidablePred A] {s t : V} {q : E}
    (st : s ≠ t) (he : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (ho : ∀ i, ¬ Ends (M := M) s t i) :
    let f := indicator M S L q A
    LiteralFeasible (openSig L q) f ∧ (∑ c, f c) = (Fintype.card V : ℝ) + 1 ∧
      terminalMass L q s f = 1 ∧ terminalMass L q t f = 1 := by
  classical
  let N := fromLabelling L
  let B := restrictLabels M S A
  let sy := netSym (G := G)
  let ir := netIrr (G := G)
  have hs : Adjacent G s t := ⟨st,q,he⟩
  have hn : ∀ i, ¬ Ends (M := restrictSpec M A) s t i := fun i h => ho i.val h
  let D := fun k : AllIndex B => allColumn N sy k
  have pt (m : V → Mask) : points m = toPointSet m := by
    ext ⟨v,j⟩
    rw [points_iff,mem_toPointSet]
    exact (by decide : ∀ (a : Mask) (k : Fin 4), hasPoint a k = true ↔ selected a k = true) _ _
  have circ (k : AllIndex B) : _root_.M08.V85.Circuit (openSig L q) (toPointSet (D k)) := by
    have H := (pointCircuit_equiv N he _).mpr
      (pointCircuit_of_open N (allColumn_minimal_after_open N sy ir (cubic_numbering N) bc hs hn k))
    rw [show numberedLabelling N = L from labelling_roundtrip L, pt] at H
    exact H
  have exists_own (p : V × Fin 4) : ∃! k : AllIndex B, p ∈ toPointSet (D k) := by
    obtain ⟨k,hk,huniq⟩ := allColumn_cover (L := B) N sy ir p.1 p.2
    have E (k : AllIndex B) : p ∈ toPointSet (D k) ↔ hasPoint (D k p.1) p.2 = true := by
      rw [← pt,points_iff]
    exact ⟨k,(E k).mpr hk,fun r h => huniq r ((E r).mp h)⟩
  let own p := (exists_own p).choose
  have own_iff (k : AllIndex B) (p : V × Fin 4) : p ∈ toPointSet (D k) ↔ own p = k := by
    obtain ⟨h,hh⟩ := (exists_own p).choose_spec
    exact ⟨fun hk => (hh _ hk).symm,fun eq => eq ▸ h⟩
  let col : AllIndex B ↪ LCols (openSig L q) :=
    ⟨fun k => ⟨toPointSet (D k),circ k⟩,fun i j e => by
      obtain ⟨v,hv⟩ := (circ i).1
      have eq : toPointSet (D i) = toPointSet (D j) := congrArg Subtype.val e
      exact ((own_iff i v).mp hv).symm.trans ((own_iff j v).mp (eq ▸ hv))⟩
  obtain ⟨z,hfeas,hobj,hz⟩ := witness_partition (openSig L q) own col own_iff
  have ind (c : LCols (openSig L q)) : z c = indicator M S L q A c := by
    rw [hz,indicator]
    apply if_congr
    · constructor
      · intro hc
        obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hc
        exact ⟨k,rfl⟩
      · rintro ⟨k,hk⟩
        exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,Subtype.ext hk⟩
    · rfl
    · rfl
  change LiteralFeasible (openSig L q) (indicator M S L q A) ∧ _
  rw [← funext ind]
  have count := num_columns_after_open (L := B) sy ir (cubic_numbering N) bc hs hn
  rw [count,Nat.cast_add,Nat.cast_one] at hobj
  have sm (f : LCols (openSig L q) → ℝ) : (∑ c, z c * f c) = ∑ a : AllIndex B, f (col a) := by
    simp_rw [hz,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun c => c ∈ Finset.univ.map col) = Finset.univ.map col by
      ext d; simp only [Finset.mem_filter,Finset.mem_univ,true_and]]
    exact Finset.sum_map _ _ _
  obtain ⟨j,hj⟩ := (N.adjNbr _ _).mp hs
  obtain ⟨k,hk⟩ := (N.adjNbr _ _).mp (sy hs)
  obtain ⟨c,hc,hd⟩ := unique_opened_part (L := B) N sy ir j k hj hk hn
  have terminal (u v : V) (hu : G.ends q = {u,v}) (j : Fin 3) (hj : N.nbr u j = v)
      (hread : ∀ a : AllIndex B, flagAt (D a u) j = true ↔ a = c) :
      terminalMass L q u z = 1 := by
    have port : L.port u j = q := (port_roundtrip L u j).symm.trans (actual_port N hu hj)
    unfold terminalMass
    rw [sm]
    change (∑ a : AllIndex B, if halfAt L u q (D a) = 1 then (1 : ℝ) else 0) = 1
    rw [← port]
    have H (a : AllIndex B) : halfAt L u (L.port u j) (D a) =
        if a = c then 1 else 0 := by
      rw [halfAt_eq]
      exact if_congr ((mem_localActive_flag L (D a) u j).trans (hread a)) rfl rfl
    simp only [H]
    have Q (a : AllIndex B) :
        (if (if a = c then (1 : ZMod 2) else 0) = 1 then (1 : ℝ) else 0) =
          if a = c then 1 else 0 := by
      by_cases h : a = c <;> simp [h]
    simp only [Q,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact ⟨hfeas,hobj,terminal s t he j hj hc,
    terminal t s (he.trans (Finset.pair_comm _ _)) k hk hd⟩

theorem balanced_column (A : J → Prop) [DecidablePred A] {s t : V} {q : E}
    (st : s ≠ t) (he : G.ends q = {s,t})
    {D : Finset (V × Fin 4)} (h : occurs M S L A D) :
    (∑ p ∈ D, halfSig L s q p) = ∑ p ∈ D, halfSig L t q p := by
  classical
  obtain ⟨c,rfl⟩ := h
  let N := fromLabelling L
  let m := allColumn N (netSym (G := G)) c
  obtain ⟨j,hj⟩ := (N.adjNbr _ _).mp (show Adjacent G s t from ⟨st,q,he⟩)
  obtain ⟨k,hk⟩ := (N.adjNbr _ _).mp (adjacent_symm G (show Adjacent G s t from ⟨st,q,he⟩))
  have hs : L.port s j = q := (port_roundtrip L s j).symm.trans (actual_port N he hj)
  have ht : L.port t k = q :=
    (port_roundtrip L t k).symm.trans (actual_port N (he.trans (Finset.pair_comm _ _)) hk)
  change halfAt L s q m = halfAt L t q m
  have a : halfAt L s q m = if flagAt (m s) j = true then 1 else 0 := by
    rw [← hs,halfAt_eq]
    exact if_congr (mem_localActive_flag L m s j) rfl rfl
  have b : halfAt L t q m = if flagAt (m t) k = true then 1 else 0 := by
    rw [← ht,halfAt_eq]
    exact if_congr (mem_localActive_flag L m t k) rfl rfl
  rw [a,b]
  exact if_congr (Iff.of_eq (congrArg (fun x : Bool => x = true)
    (allColumn_coherent_closed N (netSym (G := G)) (netIrr (G := G)) c s t j k hj hk trivial))) 
    rfl rfl

theorem complete_indicator (A : Finset J) {s t : V} {q : E}
    (st : s ≠ t) (he : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (ho : ∀ i, ¬ Ends (M := M) s t i) :
    let f := indicator M S L q (· ∈ A)
    LiteralFeasible (openSig L q) f ∧ (∑ c, f c) = (Fintype.card V : ℝ) + 1 ∧
      terminalMass L q s f = 1 ∧ terminalMass L q t f = 1 ∧
      (∀ c, 0 < f c → (∑ p ∈ c.val, halfSig L s q p) = ∑ p ∈ c.val, halfSig L t q p) := by
  obtain ⟨h,o,u,v⟩ := partition_optimum M S L (· ∈ A) st he bc ho
  refine ⟨h,o,u,v,?_⟩
  intro c hc
  by_cases H : occurs M S L (· ∈ A) c.val
  · exact balanced_column M S L _ st he H
  · exact (lt_irrefl 0 (by simpa [indicator,H] using hc)).elim

end TIR3.CutIndicators

#print axioms TIR3.CutIndicators.partition_optimum
#print axioms TIR3.CutIndicators.occurs_unit_iff

#print axioms TIR3.CutIndicators.complete_indicator
