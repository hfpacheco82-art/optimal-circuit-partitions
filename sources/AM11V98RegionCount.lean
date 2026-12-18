import M08V88GraphCount

namespace TIR2.V88.Separators
open Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} {adj : V → V → Prop} {M : SplitSpec (I := I) adj}
variable (L : SideLabels M) [Fintype I] [Fintype V] [DecidableEq I]

theorem trim_of_subset {C S : Finset I} (h : C ⊆ S) (b : I → Bool) :
    trim C (trim S b) = trim C b := by
  ext j
  by_cases hj : j ∈ C
  · simp [trim,hj,h hj]
  · simp [trim,hj]

def slice (C S : Finset I) (r : I → Bool) :=
  (seen L S).filter fun b => trim C b = r

def seamRegion (C : Finset I) (i : I) := trim C (bridgeCopy L i false).bits

theorem seamRegion_both (C : Finset I) (i : I) (P : i ∉ C) (b : Bool) :
    trim C (bridgeCopy L i b).bits = seamRegion L C i := by
  apply trim_eq_iff.mpr
  intro j hj
  have hn : j ≠ i := fun e => P (e ▸ hj)
  simp [seamRegion,bridgeCopy,hn]

theorem slice_insert {A : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L A) x y)
    (C S : Finset I) (hCS : C ⊆ S) (i : I) (hi : i ∉ S) (r : I → Bool) :
    (slice L C (insert i S) r).card =
      (slice L C S r).card + if seamRegion L C i = r then 1 else 0 := by
  let sf := bridgeCopy L i false
  let st := bridgeCopy L i true
  let b₀ := trim (insert i S) sf.bits
  let b₁ := trim (insert i S) st.bits
  have bf : b₀ i = false := by simp [b₀,sf,trim_mem (Finset.mem_insert_self _ _)]
  have bt : b₁ i = true := by simp [b₁,st,trim_mem (Finset.mem_insert_self _ _)]
  have heq : trim S b₀ = trim S b₁ := by
    dsimp [b₀,b₁,sf,st]
    rw [trim_insert,trim_insert,seamRegion_both L S i hi,seamRegion_both L S i hi]
  have b01 : b₀ ≠ b₁ := fun he => by simpa [bf,bt] using congrFun he i
  have hCI : C ⊆ insert i S := fun _ h => Finset.mem_insert_of_mem (hCS h)
  let W := slice L C (insert i S) r
  let F := W.erase b₁
  have mem_bit : b₁ ∈ W ↔ seamRegion L C i = r := by
    have H : b₁ ∈ seen L (insert i S) := (seen_mem L).mpr ⟨st,rfl⟩
    rw [show b₁ ∈ W ↔ b₁ ∈ seen L (insert i S) ∧ trim C b₁ = r by simp [W,slice]]
    rw [trim_of_subset hCI, seamRegion_both L C i (fun h => hi (hCS h))]
    simp [H]
  have inj : Set.InjOn (trim S) (↑F : Set (I → Bool)) := by
    intro p hp q hq h
    obtain ⟨x,hx⟩ := (seen_mem L).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1
    obtain ⟨y,hy⟩ := (seen_mem L).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1
    have hs : trim S x.bits = trim S y.bits := by simpa [← hx,← hy,trim_insert] using h
    by_cases hxy : x.bits i = y.bits i
    · rw [← hx,← hy]
      exact trim_eq_iff.mpr fun j hj => (Finset.mem_insert.mp hj).elim
        (fun a => a.symm ▸ hxy) (trim_eq_iff.mp hs j)
    · have eqone {z : Copy L} {e : I → Bool} (hez : trim (insert i S) z.bits = e)
          (hz : z.bits i = true) (hcut : trim S z.bits = trim S st.bits) : e = b₁ := by
        rw [← hez]
        apply trim_eq_iff.mpr
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hs
        · simpa [st] using hz
        · exact trim_eq_iff.mp hcut j hs
      cases h' : x.bits i
      · have hy' : y.bits i = true := by cases h'' : y.bits i <;> simp_all
        have hcuts := bit_diff_forces_bridge_slice L hconn hs.symm (Ne.symm hxy)
        rw [hy'] at hcuts
        exact ((Finset.mem_erase.mp hq).1 (eqone hy hy' hcuts)).elim
      · have hcuts := bit_diff_forces_bridge_slice L hconn hs hxy
        rw [h'] at hcuts
        exact ((Finset.mem_erase.mp hp).1 (eqone hx h' hcuts)).elim
  have image : F.image (trim S) = slice L C S r := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hq,hreg⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hq).2
      refine Finset.mem_filter.mpr ⟨?_,by rwa [trim_of_subset hCS]⟩
      obtain ⟨x,rfl⟩ := (seen_mem L).mp hq
      rw [trim_insert]
      exact (seen_mem L).mpr ⟨x,rfl⟩
    · intro hp
      obtain ⟨hp,hreg⟩ := Finset.mem_filter.mp hp
      obtain ⟨x,rfl⟩ := (seen_mem L).mp hp
      let q := trim (insert i S) x.bits
      have htrim : trim S q = trim S x.bits := trim_insert S i x.bits
      have hq : q ∈ W := by
        apply Finset.mem_filter.mpr
        exact ⟨(seen_mem L).mpr ⟨x,rfl⟩, by
          change trim C (trim (insert i S) x.bits) = r
          rwa [trim_of_subset hCI, ← trim_of_subset hCS x.bits]⟩
      by_cases eq : q = b₁
      · refine Finset.mem_image.mpr ⟨b₀, Finset.mem_erase.mpr ⟨b01,?_⟩, heq.trans (eq ▸ htrim)⟩
        apply Finset.mem_filter.mpr
        refine ⟨(seen_mem L).mpr ⟨sf,rfl⟩,?_⟩
        have ht : trim C b₁ = r := (Finset.mem_filter.mp hq).2 |> (fun h => eq ▸ h)
        rw [← trim_of_subset hCS b₀,heq,trim_of_subset hCS]
        exact ht
      · exact Finset.mem_image.mpr ⟨q,Finset.mem_erase.mpr ⟨eq,hq⟩,htrim⟩
  have card : (slice L C S r).card = F.card := by
    rw [← image]
    exact Finset.card_image_of_injOn inj
  change W.card = _
  rw [card]
  by_cases h : seamRegion L C i = r
  · have hh := mem_bit.mpr h
    have p := Finset.card_pos.mpr ⟨b₁,hh⟩
    rw [if_pos h,Finset.card_erase_of_mem hh]
    omega
  · dsimp only [F]
    rw [if_neg h,Finset.erase_eq_of_not_mem (mem_bit.not.mpr h),Nat.add_zero]

theorem slice_self (C : Finset I) {r : I → Bool} (hr : r ∈ seen L C) :
    (slice L C C r).card = 1 := by
  have hself {b : I → Bool} (hb : b ∈ seen L C) : trim C b = b := by
    obtain ⟨x,rfl⟩ := (seen_mem L).mp hb
    exact trim_idem C x.bits
  have h : slice L C C r = {r} := by
    ext b
    simp [slice]
    exact ⟨fun ⟨h,H⟩ => (hself h).symm.trans H,fun e => ⟨e.symm ▸ hr,e.symm ▸ hself hr⟩⟩
  simp [h]

/-- Every common-split region contains one coarse cell for itself and
one additional coarse cell per selected, non-common separator therein. -/
theorem regional_cell_count {A : V → V → Prop}
    (hconn : ∀ x y, Relation.ReflTransGen (enlarged L A) x y)
    (C T : Finset I) (hdisj : Disjoint C T) {r : I → Bool} (hr : r ∈ seen L C) :
    (slice L C (C ∪ T) r).card =
      1 + (T.filter fun i => seamRegion L C i = r).card := by
  induction T using Finset.induction_on with
  | empty => simpa using slice_self L C hr
  | @insert i T hi ih =>
    have hC : i ∉ C := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self _ _)
    have hU : i ∉ C ∪ T := by simp [hC,hi]
    have hD : Disjoint C T := Finset.disjoint_left.mpr
      fun _ h hT => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_of_mem hT)
    rw [Finset.union_insert, slice_insert L hconn C (C ∪ T)
      (by intro j hj; exact Finset.mem_union_left _ hj) i hU, ih hD]
    by_cases hc : seamRegion L C i = r
    · simp [Finset.filter_insert,hc,hi]
      omega
    · simp [Finset.filter_insert,hc]

#print axioms regional_cell_count
end
end TIR2.V88.Separators
