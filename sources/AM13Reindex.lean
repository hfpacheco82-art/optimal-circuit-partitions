import AM13Attain

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87.NetworkOpening TIR2.V87.STOrder
open TIR2.CP07.V99.AM11
open TIR2.M08.V88

namespace TIR2.V87.AM13
noncomputable section
set_option linter.unusedSectionVars false

section General
variable {P F : Type*} [Fintype P] [DecidableEq P]
variable (e : Equiv.Perm P) (S S' : P → F → ZMod 2)
variable (h : ∀ p f, S' (e p) f = S p f)

include h in
theorem reindexCircuit (A : Finset P) :
    M08.V85.Circuit S' (A.map e.toEmbedding) ↔ M08.V85.Circuit S A := by
  have H (U : Finset P) (f : F) :
      ∑ a ∈ U.map e.toEmbedding, S' a f = ∑ a ∈ U, S a f := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    exact h x f
  constructor
  · intro ⟨hn,hz,hm⟩
    refine ⟨?_,fun f => (H A f).symm.trans (hz f),?_⟩
    · simpa using hn
    · intro U hU hUn hUz
      have q := hm (U.map e.toEmbedding) (Finset.map_subset_map.mpr hU) (by simpa using hUn)
        (fun f => (H U f).trans (hUz f))
      exact Finset.map_injective _ q
  · intro ⟨hn,hz,hm⟩
    refine ⟨by simpa using hn,fun f => (H A f).trans (hz f),?_⟩
    intro U hU hUn hUz
    let W := (e.finsetCongr).symm U
    have Hmap : W.map e.toEmbedding = U := (e.finsetCongr).apply_symm_apply U
    have Wsub : W ⊆ A := Finset.map_subset_map.mp (Hmap.symm ▸ hU)
    have Wne : W.Nonempty := by rw [← Finset.map_nonempty (f := e.toEmbedding),Hmap]; exact hUn
    have Wzero (f : F) : ∑ a ∈ W, S a f = 0 := by
      rw [← H,Hmap]
      exact hUz f
    rw [← Hmap,hm W Wsub Wne Wzero]

def reindexCols : LCols S ≃ LCols S' where
  toFun c := ⟨c.val.map e.toEmbedding, (reindexCircuit e S S' h c.val).mpr c.property⟩
  invFun c := ⟨(e.finsetCongr).symm c.val, (reindexCircuit e S S' h _).mp
    (by simpa only [show ((e.finsetCongr).symm c.val).map e.toEmbedding = c.val from
      (e.finsetCongr).apply_symm_apply c.val] using c.property)⟩
  left_inv c := Subtype.ext ((e.finsetCongr).symm_apply_apply c.val)
  right_inv c := Subtype.ext ((e.finsetCongr).apply_symm_apply c.val)

theorem reindexLP (z : LCols S → ℝ) (hz : LiteralFeasible S z) :
    LiteralFeasible S' (z ∘ (reindexCols e S S' h).symm) := by
  let k := reindexCols e S S' h
  refine ⟨fun c => hz.1 _,?_,?_⟩
  · intro p
    have H := hz.2.1 (e.symm p)
    rw [← k.sum_comp]
    change (∑ c, z (k.symm (k c)) * (if p ∈ c.val.map e.toEmbedding then 1 else 0)) = 1
    simp_rw [k.symm_apply_apply]
    simpa [k,reindexCols,Finset.mem_map,e.eq_symm_apply] using H
  · intro U hU
    let W := (e.finsetCongr).symm U
    have Hmap : W.map e.toEmbedding = U := (e.finsetCongr).apply_symm_apply U
    have Gcard : W.card = U.card := by rw [← Hmap,Finset.card_map]
    have H := hz.2.2 W (Gcard.symm ▸ hU)
    rw [← k.sum_comp]
    change 1 ≤ ∑ c, z (k.symm (k c)) * (if Odd (U ∩ c.val.map e.toEmbedding).card then 1 else 0)
    simp_rw [k.symm_apply_apply,← Hmap,← Finset.map_inter,Finset.card_map]
    exact H


theorem reindex_weighted_sum (z : LCols S → ℝ) (f : LCols S → ℝ) (g : LCols S' → ℝ)
    (hg : ∀ c, g (reindexCols e S S' h c) = f c) :
    (∑ c, (z ∘ (reindexCols e S S' h).symm) c * g c) = ∑ c, z c * f c := by
  let k := reindexCols e S S' h
  rw [← k.sum_comp]
  change (∑ c, z (k.symm (k c)) * g (k c)) = _
  simp only [k.symm_apply_apply]
  change (∑ c, z c * g (reindexCols e S S' h c)) = _
  simp_rw [hg]
end General

section Physical
open TIR2.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {s t : V} {q : E}
variable (L L' : Labelling G)

def toPorts (v : V) : Fin 3 ≃ {e : E // e ∈ ports G v} :=
  Equiv.ofBijective (fun i => ⟨L.port v i, by rw [← L.onboard]; exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => (L.port v).injective (congrArg Subtype.val h),
     fun e => by
        obtain ⟨i,hi⟩ := port_onto L v e.val e.property
        exact ⟨i,Subtype.ext hi⟩⟩

def cornerPerm (v : V) : Equiv.Perm (Fin 3) := (toPorts L v).trans (toPorts L' v).symm

theorem cornerPerm_port (v : V) (j : Fin 3) :
    L'.port v (cornerPerm L L' v j) = L.port v j :=
  congrArg Subtype.val <| (toPorts L' v).apply_symm_apply ((toPorts L v) j)

def occurrenceIndexPerm (v : V) : Equiv.Perm (Fin 4) :=
  (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4).symm.trans
    ((Equiv.sumCongr (cornerPerm L L' v) (Equiv.refl (Fin 1))).trans finSumFinEquiv)

def pointPerm : Equiv.Perm (V × Fin 4) where
  toFun p := (p.1, occurrenceIndexPerm L L' p.1 p.2)
  invFun p := (p.1, (occurrenceIndexPerm L L' p.1).symm p.2)
  left_inv p := Prod.ext rfl ((occurrenceIndexPerm L L' p.1).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((occurrenceIndexPerm L L' p.1).apply_symm_apply p.2)

private theorem occ_left (v : V) (j : Fin 3) :
    occurrenceIndexPerm L L' v (Fin.castAdd 1 j) = Fin.castAdd 1 (cornerPerm L L' v j) := by
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_left]
  simp [occurrenceIndexPerm]

private theorem occ_right (v : V) :
    occurrenceIndexPerm L L' v 3 = 3 := by
  rw [show (3 : Fin 4) = (finSumFinEquiv (m:=3) (n:=1) (.inr 0)) from rfl]
  simp [occurrenceIndexPerm]

private theorem not_last (j : Fin 3) : (Fin.castAdd 1 j : Fin 4) ≠ 3 := by
  intro h
  have H := congrArg Fin.val h
  change j.val = 3 at H
  exact (Nat.ne_of_lt j.isLt) H

theorem reindex_sig (p : V × Fin 4) (f : E) :
    signature L' (pointPerm L L' p) f = signature L p f := by
  obtain ⟨v,j⟩ := p
  obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4).surjective j
  cases k with
  | inl i =>
    change signature L' (v,occurrenceIndexPerm L L' v (finSumFinEquiv (m:=3) (n:=1) (.inl i))) f = _
    rw [finSumFinEquiv_apply_left,occ_left]
    have H (j : Fin 3) : (⟨(Fin.castAdd 1 j : Fin 4).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simp only [signature,not_last,if_false,H,cornerPerm_port]
  | inr i =>
    have H : (finSumFinEquiv (m:=3) (n:=1) (.inr i)) = 3 := by
      fin_cases i
      rfl
    change signature L' (v,occurrenceIndexPerm L L' v (finSumFinEquiv (m:=3) (n:=1) (.inr i))) f = _
    simp only [H,occ_right,signature,if_true]

def qcolsEquiv (q : E) : LCols (openSig L q) ≃ LCols (openSig L' q) :=
  reindexCols (pointPerm L L') _ _ (fun p f => reindex_sig L L' p f.val)

def terminalMass (L : Labelling G) (q : E) (w : V) (z : LCols (openSig L q) → ℝ) : ℝ :=
  ∑ c, z c * (if (∑ p ∈ c.val, halfSig L w q p) = 1 then 1 else 0)

theorem reindexLP_graph (q : E) (z : LCols (openSig L q) → ℝ)
    (hF : LiteralFeasible (openSig L q) z) :
    LiteralFeasible (openSig L' q) (z ∘ (qcolsEquiv L L' q).symm) :=
  reindexLP (pointPerm L L') _ _ (fun p f => reindex_sig L L' p f.val) z hF

theorem reindex_objective (q : E) (z : LCols (openSig L q) → ℝ) :
    (∑ c, (z ∘ (qcolsEquiv L L' q).symm) c) = ∑ c, z c :=
  (qcolsEquiv L L' q).symm.sum_comp z

theorem reindex_terminalMass (q : E) (w : V) (z : LCols (openSig L q) → ℝ) :
    terminalMass L' q w (z ∘ (qcolsEquiv L L' q).symm) = terminalMass L q w z := by
  apply reindex_weighted_sum
  intro c
  have H : (∑ p ∈ c.val.map (pointPerm L L').toEmbedding, halfSig L' w q p) =
      (∑ p ∈ c.val, halfSig L w q p) := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro p _
    simp only [halfSig, Equiv.toEmbedding_apply, reindex_sig, show (pointPerm L L' p).1 = p.1 from rfl]
  change (if (∑ p ∈ c.val.map (pointPerm L L').toEmbedding, halfSig L' w q p) = 1 then 1 else 0) = _
  rw [H]

theorem arbitrary_labelling_optimum (q : E) {s t : V} (hst : s ≠ t) (he : G.ends q = {s,t})
    (bc : TIR2.V88.Separators.Biconn (Adjacent G)) :
    (∀ z, LiteralFeasible (openSig L q) z →
      terminalMass L q s z = 1 → terminalMass L q t z = 1 → (∑ c, z c) ≤ (Fintype.card V : ℝ) + 1) ∧
    (∃ z, LiteralFeasible (openSig L q) z ∧ terminalMass L q s z = 1 ∧
      terminalMass L q t z = 1 ∧ (∑ c, z c) = (Fintype.card V : ℝ) + 1) := by
  obtain ⟨ell,hu,z,hF,hL,hR,hV⟩ := graph_two_terminal_optimum hst he bc
  let L' := toLabelling ell
  constructor
  · intro w hw hws hwt
    let x := w ∘ (qcolsEquiv L L' q).symm
    have H := hu x (reindexLP_graph L L' q w hw)
      ((reindex_terminalMass L L' q s w).trans hws) ((reindex_terminalMass L L' q t w).trans hwt)
    change (∑ c, (w ∘ (qcolsEquiv L L' q).symm) c) ≤ _ at H
    simpa only [reindex_objective] using H
  · let x := z ∘ (qcolsEquiv L' L q).symm
    exact ⟨x,reindexLP_graph L' L q z hF,
      (reindex_terminalMass L' L q s z).trans hL,
      (reindex_terminalMass L' L q t z).trans hR,
      (reindex_objective L' L q z).trans hV⟩

#print axioms reindexCircuit
#print axioms reindexLP
#print axioms reindex_sig
#print axioms reindex_terminalMass
#print axioms arbitrary_labelling_optimum


theorem pointPerm_owner (p : V × Fin 4) :
    canonOwn (pointPerm L L' p) = canonOwn p := by
  obtain ⟨v,j⟩ := p
  obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4).surjective j
  cases x with
  | inl i =>
    change canonOwn (v, occurrenceIndexPerm L L' v (finSumFinEquiv (m:=3) (n:=1) (.inl i))) = _
    rw [finSumFinEquiv_apply_left,occ_left]
    simp only [canonOwn,owner,not_last,if_false]
  | inr i =>
    have H : (finSumFinEquiv (m:=3) (n:=1) (.inr i)) = 3 := by fin_cases i; rfl
    change canonOwn (v, occurrenceIndexPerm L L' v (finSumFinEquiv (m:=3) (n:=1) (.inr i))) = _
    simp only [H,occ_right]

theorem pointPerm_canonical (a : Option V) :
    (toPointSet (canonMask a)).map (pointPerm L L').toEmbedding = toPointSet (canonMask a) := by
  ext p
  obtain ⟨x,rfl⟩ := (pointPerm L L').surjective p
  simp only [Equiv.toEmbedding_apply,Finset.mem_map,canon_spec]
  rw [pointPerm_owner]
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (pointPerm L L').injective hxy ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

omit L' in
theorem arbitrary_canonical_open_circuit (q : E) {s t : V} (hst : s ≠ t) (he : G.ends q = {s,t})
    (bc : TIR2.V88.Separators.Biconn (Adjacent G)) (a : Option V) :
    M08.V85.Circuit (openSig L q) (toPointSet (canonMask a)) := by
  obtain ⟨ell,_,_,_,hc⟩ := exists_bipolar_open_full hst he bc
  let L' := toLabelling ell
  let P := pointPerm L L'
  apply (reindexCircuit P (openSig L q) (openSig L' q) (fun p f => reindex_sig L L' p f.val) _).mp
  change M08.V85.Circuit (openSig L' q) ((toPointSet (canonMask a)).map (pointPerm L L').toEmbedding)
  rw [pointPerm_canonical]
  exact canonical_open_circuit ell hst he hc a

omit L' in
theorem arbitrary_literal_slack (q : E) {s t : V} (hst : s ≠ t) (he : G.ends q = {s,t})
    (bc : TIR2.V88.Separators.Biconn (Adjacent G)) :
    ∃ ell : Labels G s t q, ∀ (z : LCols (openSig L q) → ℝ), LiteralFeasible (openSig L q) z →
      let z' := z ∘ (qcolsEquiv L (toLabelling ell) q).symm
      let U := localSlack (lookupMask ell) z'
      let D := circuitSlack (B := incidence ell hst he) (lookupMask ell)
      (∀ v, 0 ≤ U v) ∧ (∀ c, 0 ≤ D c) ∧
      4 * ((Fintype.card V : ℝ) + (terminalMass L q s z + terminalMass L q t z) / 2 - (∑ c, z c)) =
        (∑ v, U v) + (∑ c, z' c * D c) := by
  obtain ⟨ell,o,hL,hR,_⟩ := exists_bipolar_open_full hst he bc
  refine ⟨ell,fun z hF => ?_⟩
  let L' := toLabelling ell
  let z' := z ∘ (qcolsEquiv L L' q).symm
  have H := literal_exact_slack ell hst he z' (reindexLP_graph L L' q z hF) o hL hR
  change _ ∧ _ ∧ 4 * ((Fintype.card V : ℝ) + (terminalMass L' q s z' + terminalMass L' q t z') / 2 -
      (∑ c, z' c)) = _ at H
  simpa only [z',reindex_objective,reindex_terminalMass] using H

#print axioms arbitrary_canonical_open_circuit
#print axioms arbitrary_literal_slack


omit L' in
theorem admissible_partition_upper {I : Type*} [Fintype I] [DecidableEq I]
    (q : E) {s t : V} (hst : s ≠ t) (he : G.ends q = {s,t})
    (bc : TIR2.V88.Separators.Biconn (Adjacent G))
    (p : V × Fin 4 → I) (C : I → LCols (openSig L q)) (a : I)
    (hOwn : ∀ i x, x ∈ (C i).val ↔ p x = i)
    (hHalf : ∀ i, (∑ x ∈ (C i).val, halfSig L s q x) = if i = a then 1 else 0)
    (hHalf' : ∀ i, (∑ x ∈ (C i).val, halfSig L t q x) = if i = a then 1 else 0) :
    Fintype.card I ≤ Fintype.card V + 1 := by
  classical
  let i : I ↪ LCols (openSig L q) :=
    ⟨C,fun a b he => by
      obtain ⟨x,hx⟩ := (C a).property.1
      have hb : x ∈ (C b).val := by rwa [← he]
      exact ((hOwn a x).mp hx).symm.trans ((hOwn b x).mp hb)⟩
  obtain ⟨z,hF,hValue,hcoef⟩ := witness_partition (openSig L q) p i hOwn
  have sm (f : LCols (openSig L q) → ℝ) :
      (∑ c, z c * f c) = ∑ a : I, f (i a) := by
    simp_rw [hcoef,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun c => c ∈ Finset.univ.map i) = Finset.univ.map i by
      ext d; simp only [Finset.mem_filter,Finset.mem_univ,true_and]]
    exact Finset.sum_map _ _ _
  have half (w : V) (h : ∀ b, (∑ x ∈ (C b).val, halfSig L w q x) = if b = a then 1 else 0) :
      terminalMass L q w z = 1 := by
    unfold terminalMass
    rw [sm]
    have H (b : I) : (if (∑ x ∈ (i b).val, halfSig L w q x) = 1 then (1:ℝ) else 0) =
        if b = a then 1 else 0 := by
      change (if (∑ x ∈ (C b).val, halfSig L w q x) = 1 then (1:ℝ) else 0) = _
      rw [h]; split <;> simp_all
    simp_rw [H]
    simp
  have bound := (arbitrary_labelling_optimum L q hst he bc).1 z hF (half _ hHalf) (half _ hHalf')
  rw [hValue] at bound
  exact_mod_cast bound

omit L' in
theorem arbitrary_literal_saturation (q : E) {s t : V} (hst : s ≠ t) (he : G.ends q = {s,t})
    (bc : TIR2.V88.Separators.Biconn (Adjacent G)) :
    ∃ ell : Labels G s t q, ∀ (z : LCols (openSig L q) → ℝ), LiteralFeasible (openSig L q) z →
      terminalMass L q s z = 1 → terminalMass L q t z = 1 →
      let z' := z ∘ (qcolsEquiv L (toLabelling ell) q).symm
      let U := localSlack (lookupMask ell) z'
      let D := circuitSlack (B := incidence ell hst he) (lookupMask ell)
      ((∑ c, z c) = (Fintype.card V : ℝ) + 1 ↔
        (∀ v, U v = 0) ∧ (∀ c, 0 < z' c → D c = 0)) := by
  obtain ⟨ell,o,hL,hR,_⟩ := exists_bipolar_open_full hst he bc
  refine ⟨ell,fun z hF ha hb => ?_⟩
  let L' := toLabelling ell
  let z' := z ∘ (qcolsEquiv L L' q).symm
  have H := literal_upper_saturation ell hst he z' (reindexLP_graph L L' q z hF) o hL hR
    ((reindex_terminalMass L L' q s z).trans ha) ((reindex_terminalMass L L' q t z).trans hb)
  rw [show (∑ c, z' c) = ∑ c, z c from reindex_objective L L' q z] at H
  exact H

#print axioms admissible_partition_upper
#print axioms arbitrary_literal_saturation

end Physical
end
end TIR2.V87.AM13
