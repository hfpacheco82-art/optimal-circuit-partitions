import CP07V99Finite
import CP07V99Compression

namespace TIR2.CP07.V99

theorem mem_minimalMasks {xs : List Nat} {x : Nat} :
    x ∈ minimalMasks xs ↔ x ∈ xs ∧ ∀ y ∈ xs, submask y x = true → y = x := by
  rw [minimalMasks,List.mem_filter]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun y hy hs => ?_⟩
    by_contra hn
    have hh : xs.any (fun y => y != x && submask y x) = true :=
      List.any_eq_true.mpr ⟨y,hy,by simp [hn,hs]⟩
    simp [hh] at h
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    cases he : xs.any (fun y => y != x && submask y x)
    · rfl
    · obtain ⟨y,hy,hh⟩ := List.any_eq_true.mp he
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hh
      exact (hh.1 (h y hy hh.2)).elim

theorem mem_avoidTrios {k : Nat} {xs : List Nat} {x : Nat} :
    x ∈ avoidTrios k xs ↔ x ∈ xs ∧ ∀ i < k, x ≠ (7 <<< (4*i)) := by
  simp [avoidTrios,List.mem_filter,List.all_eq_true]

theorem submask_iff {a b : Nat} :
    submask a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  rw [submask,beq_iff_eq]
  constructor
  · intro h i hi
    have hb := congrArg (fun z : Nat => z.testBit i) h
    simpa [hi] using hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : a.testBit i = true
    · simp [hi,h i hi]
    · simp [Bool.eq_false_iff.mpr hi]

def joinMasks (as : List Nat) : Nat := as.foldr (· ||| ·) 0

def ExactPack (xs as : List Nat) (rem : Nat) : Prop :=
  (∀ a ∈ as, a ∈ xs ∧ a ≠ 0) ∧ as.Pairwise (fun a b => a &&& b = 0) ∧ joinMasks as = rem

theorem testBit_joinMasks (as : List Nat) (i : Nat) :
    (joinMasks as).testBit i = true ↔ ∃ a ∈ as, a.testBit i = true := by
  induction as with
  | nil => simp [joinMasks]
  | cons a as hi =>
    change (a ||| joinMasks as).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,hi]
    simp

theorem cover_of_exactPack {xs as : List Nat} {rem : Nat} (h : ExactPack xs as rem) :
    cover as.length rem xs = true := by
  induction as generalizing rem with
  | nil =>
    obtain ⟨_,_,he⟩ := h
    simp [cover,← he,joinMasks]
  | cons a as ih =>
    obtain ⟨hm,hp,he⟩ := h
    rw [List.pairwise_cons] at hp
    have ha := hm a (List.mem_cons_self)
    have hpack : ExactPack xs as (joinMasks as) :=
      ⟨fun b hb => hm b (List.mem_cons_of_mem _ hb),hp.2,rfl⟩
    have ji : (joinMasks (a::as)) = a ||| joinMasks as := rfl
    rw [ji] at he
    have ha_sub : submask a rem = true := by
      rw [submask_iff,← he]
      intro i hi
      simp [hi]
    have hrem : rem ≠ 0 := by
      intro hr
      have hh := beq_iff_eq.mp (show a &&& rem == a from ha_sub)
      simp [hr,ha.2.symm] at hh
    have hxor : rem ^^^ a = joinMasks as := by
      rw [← he]
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : a.testBit i = true
      · have ht : (joinMasks as).testBit i = false := by
          apply Bool.eq_false_iff.mpr
          intro hbb
          obtain ⟨b,hb,hb1⟩ := (testBit_joinMasks as i).1 hbb
          have hh := congrArg (fun z : Nat => z.testBit i) (hp.1 b hb)
          simpa [hi,hb1] using hh
        simp [Nat.testBit_xor,hi,ht]
      · simp [Nat.testBit_xor,Bool.eq_false_iff.mpr hi]
    simp only [List.length_cons,cover,hrem,if_false,List.any_eq_true]
    exact ⟨a,ha.1,by simp [ha_sub,hxor,ih hpack]⟩

/-- A compressed model that passes the port census is not silently discarded
once its finite support is enumerated. -/
theorem models_membership {k : Nat} {es : List Edge} {gs : List Group}
    (i : Nat) (hi : i < 2^(possibleEdges k).length) (he : inner k i = es)
    (hg : gs ∈ outside (3*k) (vacant k es) groups) (hc : accepts k es gs = true) :
    (es,gs) ∈ models k := by
  unfold models
  apply List.mem_flatMap.mpr
  use i, List.mem_range.mpr hi
  simp [he,hg,hc]

/-- A coordinate description independent of the executable search. Repetitions
of component types are allowed. The residual allowed list begins at the
chosen type, not one past it. -/
def OrderedFrom (allowed : List Group) : List Group → Prop
  | [] => True
  | g::tail => ∃ i, allowed[i]? = some g ∧ OrderedFrom (allowed.drop i) tail

def groupCensus : List Group → Group
  | [] => (0,0,0)
  | g::tail =>
    let t := groupCensus tail
    (g.1+t.1,g.2.1+t.2.1,g.2.2+t.2.2)

theorem groupCensus_cons_ne {g : Group} (hg : g.total > 0) (as : List Group) :
    groupCensus (g::as) ≠ (0,0,0) := by
  intro H
  obtain ⟨a,b,c⟩ := g
  obtain ⟨x,y,z⟩ := groupCensus as
  simp_all [Group.total,groupCensus]

theorem outside_complete {gs : List Group} {as : List Group} {n : Nat}
    (hs : OrderedFrom gs as) (hf : as.length ≤ n)
    (hp : ∀ g ∈ as, 0 < g.total) :
    as ∈ outside n (groupCensus as) gs := by
  induction as generalizing gs n with
  | nil => cases n <;> simp [outside, groupCensus]
  | cons g as ih =>
    cases n with
    | zero => simp at hf
    | succ n =>
      obtain ⟨i,hi,hs⟩ := hs
      have ha := hp g List.mem_cons_self
      have hrem := groupCensus_cons_ne ha as
      change g :: as ∈ outside (n+1) (groupCensus (g::as)) gs
      rw [outside,if_neg hrem]
      apply List.mem_flatMap.mpr
      refine ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).choose,?_⟩
      simp only [hi]
      have hfit : g.fits (groupCensus (g::as)) = true := by
        simp [Group.fits,groupCensus]
      have hsub : (groupCensus (g::as)).sub g = groupCensus as := by
        simp [Group.sub,groupCensus]
      rw [if_pos hfit,hsub]
      exact List.mem_map.mpr ⟨as,ih hs (by simpa using hf)
        (fun a h => hp a (List.mem_cons_of_mem _ h)),rfl⟩

/-- External component data need only satisfy the geometric quotient tests; no
claim of realizability for every admitted model is made. -/
theorem models_complete_of_census {k i : Nat} {ps : List Group}
    (hi : i < 2^(possibleEdges k).length) (hs : OrderedFrom groups ps)
    (hf : ps.length ≤ 3*k) (hcensus : groupCensus ps = vacant k (inner k i))
    (hpos : ∀ g ∈ ps, 0 < g.total) (hc : accepts k (inner k i) ps = true) :
    (inner k i,ps) ∈ models k := by
  apply models_membership i hi rfl _ hc
  rw [← hcensus]
  exact outside_complete hs hf hpos

end TIR2.CP07.V99
