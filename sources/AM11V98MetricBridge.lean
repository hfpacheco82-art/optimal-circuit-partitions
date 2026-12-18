import CP07V98Metric
import CP07V96ExactSpectrum

namespace AM11.V98
open scoped BigOperators
open TIR2.CP07.V96
open Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {E L R : Type*} [Fintype E] [DecidableEq E] [Fintype L] [Fintype R]

def fibres (p : E → L) (a : L) : Finset E := Finset.univ.filter (p · = a)

theorem mem_fibres (p : E → L) (a : L) (x : E) :
    x ∈ fibres p a ↔ p x = a := by simp [fibres]

theorem fibres_injective (p : E → L) (hp : Function.Surjective p) :
    Function.Injective (fibres p) := by
  intro a b h
  obtain ⟨x,hx⟩ := hp a
  exact hx.symm.trans ((mem_fibres p b x).mp (h ▸ (mem_fibres p a x).mpr hx))

def fromOwners (p : E → L) (u : L) (hp : Function.Surjective p) :
    CP07V98.Partition E where
  closed := (Finset.univ.filter (· ≠ u)).map ⟨fibres p,fibres_injective p hp⟩
  nonempty_piece := by
    intro C hc
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨x,hx⟩ := hp a
    exact ⟨x,(mem_fibres p a x).mpr hx⟩
  pairwise_disjoint := by
    intro A hA B hB hn
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hB
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    have hh := ((mem_fibres p a x).mp hxa).symm.trans ((mem_fibres p b x).mp hxb)
    exact hn (congrArg (fibres p) hh)

theorem fromOwners_passage (p : E → L) (u : L) (hp : Function.Surjective p) :
    (fromOwners p u hp).passage = fibres p u := by
  ext x
  simp only [CP07V98.Partition.passage, Finset.mem_compl, Finset.mem_biUnion, fromOwners,
    Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
    id_eq, mem_fibres]
  constructor
  · intro no
    apply not_ne_iff.mp
    intro hh
    exact no ⟨fibres p (p x),⟨p x,hh,rfl⟩,(mem_fibres p (p x) x).mpr rfl⟩
  · intro h
    rintro ⟨C,⟨a,ha,rfl⟩,hx⟩
    exact ha (((mem_fibres p a x).mp hx).symm.trans h)

theorem parity_eq_one (n : ℕ) : (n : Bit) = 1 ↔ Odd n := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.odd_iff]

theorem filter_fibre (p : E → L) (H : Finset E) (a : L) :
    H.filter (p · = a) = H ∩ fibres p a := by
  ext x; simp [mem_fibres]

theorem count_fromOwners (p : E → L) (u : L) (hp : Function.Surjective p) (H : Finset E) :
    (fromOwners p u hp).count H = ((closedLeft p u H).card : ℝ) := by
  unfold CP07V98.Partition.count CP05Walsh.reading CP07V98.Partition.mass
  let S := (Finset.univ : Finset L).filter (· ≠ u)
  let f : L ↪ Finset E := ⟨fibres p,fibres_injective p hp⟩
  change (∑ C : Finset E, if Odd (H ∩ C).card then if C ∈ S.map f then 1 else 0 else 0) = _
  have split (C : Finset E) :
      (if Odd (H ∩ C).card then if C ∈ S.map f then (1:ℝ) else 0 else 0) =
      if C ∈ S.map f then if Odd (H ∩ C).card then 1 else 0 else 0 := by split_ifs <;> rfl
  simp_rw [split]
  rw [← Finset.sum_filter]
  have F : (Finset.univ : Finset (Finset E)).filter (· ∈ S.map f) = S.map f := by ext; simp
  rw [F,Finset.sum_map,Finset.sum_boole]
  have he : S.filter (fun a => Odd (H ∩ f a).card) = closedLeft p u H := by
    ext a
    simp [S,f,closedLeft,filter_fibre,parity_eq_one]
  rw [he]

theorem count_fromOwners_right (q : E → R) (v : R) (hq : Function.Surjective q) (H : Finset E) :
    (fromOwners q v hq).count H = ((closedRight q v H).card : ℝ) :=
  count_fromOwners q v hq H

variable (p : E → L) (q : E → R) (u : L) (v : R)
variable [Fintype (OverlapComponents p q)]

def cap (c : OverlapComponents p q) : ℕ := (componentCounts p q u v c).A

theorem totalA_eq_sum :
    totalA ((Finset.univ.toList : List (OverlapComponents p q)).map (componentCounts p q u v)) =
    ∑ c, cap p q u v c := by simp [totalA,cap,List.map_map,Function.comp_def]

/-- The actual v98 metric on physical occurrence subsets, not the
abstract max over a newly postulated collection of row parity vectors. -/
theorem balanced_radius_fromOwners (hp : Function.Surjective p) (hq : Function.Surjective q)
    (balance : ∀ c, (componentCounts p q u v c).left = (componentCounts p q u v c).right) :
    CP07V98.radius (fromOwners p u hp) (fromOwners q v hq) = ((∑ c,cap p q u v c : ℕ) : ℝ) := by
  let cs := (Finset.univ.toList : List (OverlapComponents p q)).map (componentCounts p q u v)
  let a := totalA cs
  have eqAB : totalA cs = totalB cs := by
    have H (c : OverlapComponents p q) : (componentCounts p q u v c).A =
        (componentCounts p q u v c).B := by
      simp only [ComponentCounts.A,ComponentCounts.B,balance c]
    simp only [cs,totalA,totalB,List.map_map,Function.comp_def,H]
  rw [← totalA_eq_sum p q u v]
  change _ = (a : ℝ)
  have read_eq (H : Finset E) :
      (fromOwners p u hp).count H - (fromOwners q v hq).count H =
      ((closedLeft p u H).card - (closedRight q v H).card : ℤ) := by
    rw [count_fromOwners p u hp H,count_fromOwners_right q v hq H]
    push_cast
    rfl
  have spec (z : ℤ) := literal_closed_difference_spectrum p q u v z
  have bound (z : ℤ) (hz : ∃ H, (closedLeft p u H).card - ((closedRight q v H).card : ℤ) = z) :
      |z| ≤ (a : ℤ) := by
    have h := (spec z).mp hz
    change (if (∀ e, p e = u ↔ q e = v) then EvenI (totalA cs) (totalB cs) z
      else I (totalA cs) (totalB cs) z) at h
    rw [← eqAB] at h
    split at h
    · exact abs_le.mpr h.1
    · exact abs_le.mpr h
  apply le_antisymm
  · apply CP07V98.radius_le
    intro H
    rw [read_eq, ← Int.cast_abs]
    exact_mod_cast (bound _ ⟨H,rfl⟩)
  · have attain : ∃ H, (closedLeft p u H).card - ((closedRight q v H).card : ℤ) = (a : ℤ) := by
      apply (spec (a : ℤ)).mpr
      by_cases he : ∀ e, p e = u ↔ q e = v
      · have na : hasActivity cs = false := Bool.eq_false_iff.mpr (fun h =>
          ((has_activity_exact p q u v).mp h) he)
        have hpar := (totals_inactive_even cs na).1
        rw [if_pos he]
        change EvenI (totalA cs) (totalB cs) _
        rw [← eqAB]
        exact ⟨by unfold I a; omega, by change (totalA cs : ℤ) % 2 = 0; omega⟩
      · rw [if_neg he]
        change I (totalA cs) (totalB cs) _
        rw [← eqAB]
        unfold I a
        omega
    obtain ⟨H,h⟩ := attain
    have hR := CP07V98.abs_le_radius (fromOwners p u hp) (fromOwners q v hq) H
    rw [read_eq,h,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg a)] at hR
    exact hR

#print axioms balanced_radius_fromOwners
end
end AM11.V98
