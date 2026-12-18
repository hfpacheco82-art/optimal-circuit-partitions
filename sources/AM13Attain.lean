import AM13LiteralLP
import AM11V99Localize

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V80
open TIR2.V87.NetworkOpening TIR2.V87.STOrder
open TIR2.CP07.V99.AM11
open TIR2.M08.V88

namespace TIR2.V87.AM13
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {s t : V} {q : E}
variable (ell : Labels G s t q) (hst : s ≠ t) (he : G.ends q = {s,t})

private theorem zeroBits : ∀ (m : Fin 16), (∀ j : Fin 4, bit m j.val = 0) → m = 0 := by decide
private theorem trioBits : ∀ (m : Fin 16),
    bit m 3 = 0 → flag m 1 = 0 → flag m 2 = 0 → m ≠ 0 → m = 7 := by decide
private theorem starFlag : ∀ (m : Fin 16) (i : Fin 3),
    bit m 0 = 0 → bit m 1 = 0 → bit m 2 = 0 → flag m i = bit m 3 := by decide
private theorem zeroFlag : ∀ i : Fin 3, flag 0 i = 0 := by decide
private theorem trioMembership (v w : V) (j : Fin 4) :
    (w,j) ∈ toPointSet (canonMask (.some v)) ↔ w = v ∧ j ≠ 3 := by
  rw [canon_spec]
  by_cases h : j = 3 <;> simp [canonOwn,owner,h]
private theorem starMembership (v : V) (j : Fin 4) :
    (v,j) ∈ toPointSet (canonMask (.none)) ↔ j = 3 := by
  rw [canon_spec]
  by_cases h : j = 3 <;> simp [canonOwn,owner,h]

theorem canonical_open_circuit
    (hconn : ∀ v, Relation.ReflTransGen (incidence ell hst he).adj s v) (a : Option V) :
    M08.V85.Circuit (openSig (toLabelling ell) q) (toPointSet (canonMask a)) := by
  classical
  let L := toLabelling ell
  have Hclosed : ∀ e, ∑ p ∈ toPointSet (canonMask a), signature L p e = 0 := by
    apply (pointSet_zero_iff L _).mpr
    intro e u hu v hv
    cases a with
    | none =>
      change e ∈ localActive L (fun _ => starMask) u ↔ e ∈ localActive L (fun _ => starMask) v
      obtain ⟨i,hi⟩ := port_onto L u e ((mem_ports G u e).mpr hu)
      obtain ⟨j,hj⟩ := port_onto L v e ((mem_ports G v e).mpr hv)
      have A : e ∈ localActive L (fun _ => starMask) u := by
        rw [← hi]; simp [localActive,(L.port u).injective.eq_iff,show ∀ j : Fin 3, flagAt starMask j = true by decide]
      have B : e ∈ localActive L (fun _ => starMask) v := by
        rw [← hj]; simp [localActive,(L.port v).injective.eq_iff,show ∀ j : Fin 3, flagAt starMask j = true by decide]
      exact ⟨fun _ => B, fun _ => A⟩
    | some w =>
      change e ∈ localActive L (singleTrio w) u ↔ e ∈ localActive L (singleTrio w) v
      rw [singleTrio_no_flag L w u,singleTrio_no_flag L w v]
  refine ⟨?_,fun e => Hclosed e.val,?_⟩
  · cases a with
    | none => exact ⟨(s,3),(starMembership s 3).mpr rfl⟩
    | some v => exact ⟨(v,0),(trioMembership v v 0).mpr ⟨rfl,by decide⟩⟩
  intro A hSub hA hZero
  have hC : TIR2.V87.coherent (B := incidence ell hst he) (maskSubset A) :=
    fun {_ _ _ _} hm => coherent_mask_of_open ell hst he A hZero hm
  apply Finset.Subset.antisymm hSub
  cases a with
  | none =>
    have H (v : V) (i : Fin 3) : flag (maskSubset A v) i = bit (maskSubset A v) 3 := by
      have Z (j : Fin 4) (hj : j ≠ 3) : bit (maskSubset A v) j.val = 0 := by
        rw [bit_maskSubset,if_neg]; exact fun h => hj ((starMembership v j).mp (hSub h))
      exact starFlag _ i (Z 0 (by decide)) (Z 1 (by decide)) (Z 2 (by decide))
    have eqStep {u v : V} (h : (incidence ell hst he).adj u v) :
        bit (maskSubset A u) 3 = bit (maskSubset A v) 3 := by
      obtain ⟨i,j,hij⟩ := h
      simpa only [H] using hC hij
    have eqAll (v : V) : bit (maskSubset A s) 3 = bit (maskSubset A v) 3 := by
      have h := hconn v
      induction h with
      | refl => rfl
      | tail _ h ih => exact ih.trans (eqStep h)
    obtain ⟨⟨w,j⟩,hw⟩ := hA
    have hjs := (starMembership w j).mp (hSub hw)
    subst j
    rintro ⟨v,j⟩ hp
    have hj := (starMembership v j).mp hp
    subst j
    have E : bit (maskSubset A w) (3 : Fin 4).val = bit (maskSubset A v) (3 : Fin 4).val := (eqAll w).symm.trans (eqAll v)
    rw [bit_maskSubset A w 3,bit_maskSubset A v 3,if_pos hw] at E
    by_contra ht
    rw [if_neg ht] at E
    contradiction
  | some v =>
    have off (w : V) (h : w ≠ v) : maskSubset A w = 0 := by
      apply zeroBits
      intro j
      rw [bit_maskSubset,if_neg]
      exact fun ha => h ((trioMembership v w j).mp (hSub ha)).1
    have noStar : bit (maskSubset A v) 3 = 0 := by
      change bit (maskSubset A v) (3 : Fin 4).val = 0
      rw [bit_maskSubset,if_neg]
      exact fun ha => ((trioMembership v v 3).mp (hSub ha)).2 rfl
    have high (i : Fin 3) (hi : i ≠ 0) : flag (maskSubset A v) i = 0 := by
      obtain ⟨w,j,hm⟩ := (incidence ell hst he).high_has_mate v i hi
      have hn : w ≠ v := fun h => (incidence ell hst he).loopless (h ▸ hm)
      rw [hC hm,off w hn,zeroFlag]
    have hn : maskSubset A v ≠ 0 := by
      obtain ⟨⟨w,j⟩,hw⟩ := hA
      have hwv := ((trioMembership v w j).mp (hSub hw)).1
      subst w
      intro hz
      have hb := bit_maskSubset A v j
      rw [if_pos hw,hz] at hb
      simp [bit] at hb
    have H := trioBits (maskSubset A v) noStar (high 1 (by decide)) (high 2 (by decide)) hn
    rintro ⟨w,j⟩ hw
    obtain ⟨rfl,hj⟩ := (trioMembership v w j).mp hw
    have hj' : bit 7 j.val = 1 := by fin_cases j <;> first | decide | exact (hj rfl).elim
    have J := bit_maskSubset A w j
    rw [H,hj'] at J
    by_cases ht : (w,j) ∈ A
    · exact ht
    · rw [if_neg ht] at J
      contradiction


theorem canonical_two_terminal_attains
    (hconn : ∀ v, Relation.ReflTransGen (incidence ell hst he).adj s v) :
    ∃ z, LiteralFeasible (openSig (toLabelling ell) q) z ∧ leftMass ell z = 1 ∧
      rightMass ell z = 1 ∧ (∑ c, z c) = (Fintype.card V : ℝ) + 1 := by
  classical
  let L := toLabelling ell
  let c : Option V → LCols (openSig L q) := fun a =>
    ⟨toPointSet (canonMask a),canonical_open_circuit ell hst he hconn a⟩
  have owns (a : Option V) (p : V × Fin 4) : p ∈ (c a).val ↔ canonOwn p = a := canon_spec a p
  let i : Option V ↪ LCols (openSig L q) :=
    ⟨c,fun a b hab => by
      obtain ⟨p,hp⟩ := (c a).property.1
      have hp' : p ∈ (c b).val := by rwa [← hab]
      exact ((owns a p).mp hp).symm.trans ((owns b p).mp hp')⟩
  obtain ⟨z,hF,hvalue,hcoef⟩ := witness_partition (openSig L q) canonOwn i owns
  have sum_indicator (f : LCols (openSig L q) → ℝ) :
      (∑ col, z col * f col) = ∑ a : Option V, f (i a) := by
    simp_rw [hcoef,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun c => c ∈ Finset.univ.map i) = Finset.univ.map i by ext d; simp only [Finset.mem_filter,Finset.mem_univ,true_and]]
    exact Finset.sum_map _ _ _
  have half (v : V) (hv : v ∈ G.ends q) (a : Option V) :
      (∑ p ∈ (i a).val, halfSig L v q p) = (if a = none then 1 else 0) := by
    change halfAt L v q (canonMask a) = _
    cases a with
    | none => simpa [canonMask,partitionCols] using halfAt_stars L v q hv
    | some w => simpa [canonMask,partitionCols] using halfAt_trio L v q w
  have sum_half (v : V) (hv : v ∈ G.ends q) :
      (∑ col : LCols (openSig L q), z col * (if (∑ p ∈ col.val, halfSig L v q p) = 1 then 1 else 0)) = 1 := by
    rw [sum_indicator]
    simp_rw [half v hv]
    have b (a : Option V) : (if (if a = none then (1:ZMod 2) else 0) = 1 then (1:ℝ) else 0) =
        if a = none then 1 else 0 := by split <;> simp_all
    simp_rw [b]
    simp
  exact ⟨z,hF,sum_half s (by simp [he]),sum_half t (by simp [he]),by simpa using hvalue⟩

theorem exists_bipolar_open_full (bc : TIR2.V88.Separators.Biconn (Adjacent G)) :
    ∃ (ell : Labels G s t q) (o : BipolarData (incidence ell hst he)),
      o.minorityDown s = true ∧ o.minorityDown t = false ∧
      ∀ v, Relation.ReflTransGen (incidence ell hst he).adj s v := by
  obtain ⟨f,hs⟩ := exists_st_order G bc ⟨hst,q,he⟩
  obtain ⟨ell,o,_,hLeft,hRight⟩ := exists_labels_of_st_full G hst he hs
  exact ⟨ell,o,hLeft,hRight,open_connected_of_st G hst he hs ell⟩

include hst he in
theorem graph_two_terminal_optimum (bc : TIR2.V88.Separators.Biconn (Adjacent G)) :
    ∃ ell : Labels G s t q,
      (∀ z, LiteralFeasible (openSig (toLabelling ell) q) z →
        leftMass ell z = 1 → rightMass ell z = 1 → (∑ c, z c) ≤ (Fintype.card V : ℝ) + 1) ∧
      (∃ z, LiteralFeasible (openSig (toLabelling ell) q) z ∧ leftMass ell z = 1 ∧
        rightMass ell z = 1 ∧ (∑ c, z c) = (Fintype.card V : ℝ) + 1) := by
  obtain ⟨ell,o,hL,hR,conn⟩ := exists_bipolar_open_full (G := G) hst he bc
  exact ⟨ell,fun z hF => literal_two_terminal_upper ell hst he z hF o hL hR,
    canonical_two_terminal_attains ell hst he conn⟩

#print axioms canonical_open_circuit
#print axioms canonical_two_terminal_attains
#print axioms exists_bipolar_open_full
#print axioms graph_two_terminal_optimum

end
end TIR2.V87.AM13
