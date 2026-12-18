import TIR3PaletteNoSingleton

namespace TIR3.PalettePairs
open Finset SimpleGraph TIR3.PaletteIncidenceGraph
variable {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
  [DecidableEq V] [DecidableEq I] [DecidableEq C]

def fibre (comp : V → I) (i : I) := (univ : Finset V).filter fun v => comp v = i
def row (comp : V → I) (pal : V → Finset C) (i : I) := (fibre comp i).biUnion pal
def allowance (b : ℕ) := b + if b ≤ 2 then 1 else 0

/-- Abstract form of the whole equality argument in §8.2, including
singleton exclusion. The fibres are intended to be the components of
the tricolour graph. H is the palette-intersection graph (or a suitable
spanning subgraph). -/
theorem all_components_pairs (H : SimpleGraph V) (hc : H.Connected)
    (hdelete : ∀ v, (H.induce {w | w ≠ v}).Connected)
    (comp : V → I) (surj : Function.Surjective comp) (pal : V → Finset C)
    (overlap : ∀ {u v}, H.Adj u v → ∃ c ∈ pal u, c ∈ pal v)
    (twice : ∀ c, ∃ u v, u ≠ v ∧ c ∈ pal u ∧ c ∈ pal v)
    (ncol : Fintype.card C = Fintype.card V + 1)
    (cap : ∀ i, (row comp pal i).card ≤ allowance (fibre comp i).card) :
    (incidence (row comp pal)).IsTree ∧ ∀ i, (fibre comp i).card = 2 := by
  classical
  let k := Fintype.card V
  let sz := fun i => (fibre comp i).card
  let small : Finset I := univ.filter fun i => sz i ≤ 2
  let big : Finset I := univ.filter fun i => ¬ sz i ≤ 2
  have compSum : (∑ i, sz i) = k := by
    exact (card_eq_sum_card_fiberwise (f := comp) (s := univ) (t := univ) (by simp)).symm
  have budgetSum : (∑ i, allowance (sz i)) = k + small.card := by
    simp only [allowance, sum_add_distrib, compSum, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rfl
  have classes : Fintype.card I = small.card + 0 + big.card := by
    simpa [small,big] using
      (filter_card_add_filter_neg_card_eq_card (s := (univ : Finset I))
        (fun i => sz i ≤ 2)).symm
  have pin (v : V) : pal v ⊆ row comp pal (comp v) := by
    intro x h
    exact mem_biUnion.mpr ⟨v,by simp [fibre],h⟩
  have occurs (c : C) : ∃ i, c ∈ row comp pal i := by
    obtain ⟨u,v,_,hu,hv⟩ := twice c
    exact ⟨comp u,pin u hu⟩
  have conn := connected_incidence H hc comp surj pal (row comp pal) pin overlap occurs
  have hsum : (∑ i, (row comp pal i).card) ≤ ∑ i, allowance (sz i) :=
    sum_le_sum (fun i _ => cap i)
  rw [budgetSum] at hsum
  obtain ⟨hbig, tree⟩ := tree_from_capacity (row comp pal) conn k small.card 0 big.card
    classes ncol (by simpa using hsum)
  refine ⟨tree,?_⟩
  have ed := (isTree_iff_connected_and_card.mp tree).2
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, incidence_edge_count,
    Nat.card_eq_fintype_card, Fintype.card_sum, classes, ncol, hbig] at ed
  have tight (i : I) : (row comp pal i).card = allowance (sz i) := by
    by_contra ht
    have hh := sum_lt_sum (fun j (_ : j ∈ (univ : Finset I)) => cap j)
      ⟨i,mem_univ _,lt_of_le_of_ne (cap i) ht⟩
    rw [budgetSum] at hh
    change _ + 1 = small.card + 0 + 0 + (k + 1) at ed
    omega
  intro i
  have iSmall : sz i ≤ 2 := by
    by_contra hn
    have HH : 0 < big.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
    omega
  obtain ⟨v,hv⟩ := surj i
  have pos : 0 < sz i := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  by_contra hh
  have one : sz i = 1 := by change sz i ≠ 2 at hh; omega
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  have hvw : v = w := mem_singleton.mp (hw ▸ (mem_filter.mpr ⟨mem_univ v,hv⟩ : v ∈ fibre comp i))
  subst w
  have single (w : V) (he : comp w = comp v) : w = v :=
    mem_singleton.mp (hw ▸ (mem_filter.mpr ⟨mem_univ w,he.trans hv⟩ : w ∈ fibre comp i))
  have two : (row comp pal i).card = 2 := by
    rw [tight,one]; decide
  obtain ⟨c₁,h₁,c₂,h₂,hne⟩ := one_lt_card.mp (show 1 < (row comp pal i).card by omega)
  have other (c : C) : ∃ w, w ≠ v ∧ c ∈ pal w := by
    obtain ⟨a,b,hab,ha,hb⟩ := twice c
    by_cases h : a = v
    · exact ⟨b,by rintro rfl; exact hab h,hb⟩
    · exact ⟨a,h,ha⟩
  obtain ⟨x,hx,hx₁⟩ := other c₁
  obtain ⟨y,hy,hy₂⟩ := other c₂
  exact TIR3.PaletteNoSingleton.singleton_impossible H comp pal (row comp pal) v
    (hdelete v) tree.IsAcyclic pin overlap single hne (hv.symm ▸ h₁) (hv.symm ▸ h₂) hx hy hx₁ hy₂

end TIR3.PalettePairs

#print axioms TIR3.PalettePairs.all_components_pairs
