import TIR3ClosedColourRigidity
import AM13PhysicalLocalize
import AM11V99Localize
import M05V70Attainment

open Finset
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99.AM11 TIR2.CP07.V96 TIR2.V87.AM13 TIR2.V80 TIR2.V88.Separators
open TIR3.ClosedColourRigidity
namespace TIR3.OriginalClosedRigidity
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

theorem canon_corner (v : V) (j : Fin 3) : canonOwn (v,j.castSucc) = some v := by
  fin_cases j <;> rfl

theorem canon_star (v : V) : canonOwn (v,(3 : Fin 4)) = none := rfl

/-- A whole canonical trio within a literal circuit forces equality by
minimality, not merely equality of the local three corner selections. -/
theorem whole_trio (a : V → Mask) (hm : minimal L a) (v : V)
    (h : a v = (true,true,true,false)) : a = singleTrio v := by
  have sub : ∀ w, subMask (singleTrio v w) (a w) := by
    intro w
    by_cases hw : w = v
    · subst w; simp [singleTrio,h,subMask,cornerTrio]
    · simp [singleTrio,hw,subMask,zeroMask]
  have htr := singleTrio_minimal L v
  exact (hm.2.2 _ sub htr.1 htr.2.1).symm

/-- Any closed overlap component in an admissible optimum is a shared
canonical trio. The conclusion identifies the full circuit, not just
a singleton on one side of the overlap graph. -/
theorem original_closed_rigidity (e : E) (s t : V) (st : s ≠ t)
    (hend : G.ends e = {s,t}) (bc : Biconn (Adjacent G)) (b : I)
    (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hhalves : ∀ i, halfAt L s e (m i) = halfAt L t e (m i))
    (hcard : Fintype.card I = Fintype.card V + 1)
    (i : I) (hi : rc r i ≠ lc r none) :
    ∃ v, m i = singleTrio v := by
  classical
  have hs : s ∈ G.ends e := by simp [hend]
  have ht : t ∈ G.ends e := by simp [hend]
  have hI : Fintype.card (Option V) = Fintype.card I := by simpa using hcard.symm
  obtain ⟨same,bal⟩ := pass_balance_two L r m own e s t hs ht b
    (arbitrary_canonical_open_circuit L e st hend bc) hm hport hhalves hI (by
      intro z hz hzs hzt
      simpa using (arbitrary_labelling_optimum L e st hend bc).1 z hz hzs hzt)
  let c := rc r i
  let S : Finset V := univ.filter fun v => lc r (some v) = c
  let C := {j : I // rc r j = c}
  let j₀ : C := ⟨i,rfl⟩
  let a : C → V → Mask := fun j => m j.val
  have hmin (j : C) : minimal L (a j) :=
    closeMinimal L e st hend _ (hm j.val) (hhalves j.val)
  have noStar (j : C) (v : V) : (a j v).2.2.2 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hh : selected (m j.val v) (3 : Fin 4) = true := h
    have ho := (own j.val (v,3)).mp ((mem_toPointSet _ _ _).mpr hh)
    have hR := aligned r (v,(3 : Fin 4))
    rw [canon_star,ho,j.property] at hR
    exact hi hR.symm
  have owns_mem (j : C) {v : V} (h : a j v ≠ zeroMask) : v ∈ S := by
    obtain ⟨k,hk⟩ := corner_nonzero _ (noStar j v) h
    have hr := (own j.val (v,k.castSucc)).mp ((mem_toPointSet _ _ _).mpr hk)
    have hh := aligned r (v,k.castSucc)
    rw [canon_corner,hr,j.property] at hh
    exact mem_filter.mpr ⟨mem_univ _,hh⟩
  have nonempty (j : C) : ∃ v, a j v ≠ zeroMask := (hmin j).2.1
  obtain ⟨u,hu⟩ := nonempty j₀
  have neS : S.Nonempty := ⟨u,owns_mem j₀ hu⟩
  by_cases shared : ∃ (j : C) (v : V), a j = singleTrio v
  · obtain ⟨j,v,hj⟩ := shared
    have hpar (p : Pt V) : canonOwn p = some v ↔ r p = j.val := by
      rw [← canon_spec,← own]
      change _ ↔ p ∈ toPointSet (a j)
      rw [hj]
      rfl
    have hj₀ := owns_mem j₀ hu
    have huv : u = v := by
      apply Classical.byContradiction
      intro hn
      have hh := shared_isolated r (some v) j.val hpar (some u) (fun h => hn (Option.some.inj h))
      exact hh (j.property.trans (mem_filter.mp hj₀).2.symm)
    subst u
    obtain ⟨k,hk⟩ := corner_nonzero _ (noStar j₀ v) hu
    have har : r (v,k.castSucc) = i := (own i _).mp ((mem_toPointSet _ _ _).mpr hk)
    have hbr : r (v,k.castSucc) = j.val := (hpar _).mp (canon_corner v k)
    have eq : i = j.val := har.symm.trans hbr
    exact ⟨v,eq ▸ hj⟩
  · exfalso
    have hLeft : (AM11.V98.lefts canonOwn r c).card = S.card := by
      let f : V ↪ Option V := ⟨some,fun _ _ h => Option.some.inj h⟩
      have equ : AM11.V98.lefts canonOwn r c = S.map f := by
        ext x
        simp only [AM11.V98.lefts, mem_filter, mem_univ, true_and]
        change lc r x = c ↔ x ∈ S.map f
        cases x with
        | none => simp [S,f,Ne.symm hi,c]
        | some v => simp [S,f]
      rw [equ,card_map]
    have hRight : Fintype.card C = (AM11.V98.rights canonOwn r c).card := by
      apply Fintype.card_of_subtype
      intro j
      simp only [AM11.V98.rights,mem_filter,mem_univ,true_and]
      rfl
    have balance : Fintype.card C = S.card := hRight.trans (((bal c).2).symm.trans hLeft)
    let w (v : {x // x ∈ S}) (k : Fin 3) : C := ⟨r (v.val,k.castSucc),by
      have hh := aligned r (v.val,k.castSucc)
      rw [canon_corner] at hh
      exact hh.symm.trans (mem_filter.mp v.property).2⟩
    have w_spec (v : {x // x ∈ S}) (k : Fin 3) (j : C) :
        selected (a j v.val) k.castSucc = true ↔ w v k = j := by
      rw [← mem_toPointSet,own]
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    have closed (j : C) : e ∉ localActive L (a j) s := by
      intro hh
      have hne : j.val ≠ b := fun he => hi (j.property.symm.trans (he ▸ same))
      have hzero : halfAt L s e (m j.val) = 0 := by simp [hport,hne]
      rw [halfAt_eq,if_pos hh] at hzero
      exact one_ne_zero hzero
    exact closed_nontrio_impossible L S a bc e hend neS balance w w_spec
      (fun j => (hmin j).1) noStar
      (fun j v he => shared ⟨j,v,whole_trio L _ (hmin j) v he⟩)
      (fun j v hv => Classical.byContradiction (fun h => hv (owns_mem j h))) nonempty closed

end TIR3.OriginalClosedRigidity

#print axioms TIR3.OriginalClosedRigidity.original_closed_rigidity
