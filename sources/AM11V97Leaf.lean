import M08V88GraphSplit
import CP07V97GraphCosts

open scoped BigOperators
open TIR2.V88.Separators

namespace CP07V97.AM11
noncomputable section
open Classical

variable {V I : Type*} [Fintype V] {adj : V → V → Prop}
variable {M : SplitSpec (I := I) adj}

/-- The true vertices of a side, excluding the two duplicated endpoints. -/
def sideInterior (L : SideLabels M) (i : I) (t : Bool) : Finset V :=
  Finset.univ.filter (fun x => ¬ Endpoint M i x ∧ L.side i x = t)

@[simp] theorem mem_sideInterior (L : SideLabels M) (i : I) (t : Bool) (x : V) :
    x ∈ sideInterior L i t ↔ ¬ Endpoint M i x ∧ L.side i x = t := by
  simp [sideInterior]

/-- Every side of an actual selected separator has at least four interior
vertices. We count the two available incidences without the degree-sum formula:
for a side of size 1, 2, or 3 the simple internal adjacencies cannot supply the
remaining cubic degrees. Shared neighbours are counted with multiplicity two. -/
theorem sideInterior_card_ge_four (L : SideLabels M)
    (sym : Symmetric adj) (irr : Irreflexive adj) (cub : Cubic adj)
    (i : I) (t : Bool) : 4 ≤ (sideInterior L i t).card := by
  let S := sideInterior L i t
  obtain ⟨a,ha,ua⟩ := L.port i (M.left i) (.inl rfl) t
  obtain ⟨b,hb,ub⟩ := L.port i (M.right i) (.inr rfl) t
  have haS : a ∈ S := (mem_sideInterior L i t a).mpr ⟨ha.1,ha.2.2⟩
  have hbS : b ∈ S := (mem_sideInterior L i t b).mpr ⟨hb.1,hb.2.2⟩
  have positive : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
  let ia (x : V) : Nat := if x = a then 1 else 0
  let ib (x : V) : Nat := if x = b then 1 else 0
  have bs (x : V) (hx : x ∈ S) : 3 ≤ S.card - 1 + (ia x + ib x) := by
    obtain ⟨y,z,w,hyz,hyw,hzw,hn⟩ := cub x
    let A : Finset V := if x = a then {M.left i} else ∅
    let B : Finset V := if x = b then {M.right i} else ∅
    have H (v : V) (hv : adj x v) : v ∈ (S.erase x ∪ A) ∪ B := by
      have hx' := (mem_sideInterior L i t x).mp hx
      by_cases hl : Endpoint M i v
      · rcases hl with h|h
        · subst v
          have e : x = a := ua x ⟨hx'.1, sym hv, hx'.2⟩
          exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (by simp [A,e]))))
        · subst v
          have e : x = b := ub x ⟨hx'.1, sym hv, hx'.2⟩
          exact Finset.mem_union.mpr (.inr (by simp [B,e]))
      · have ht' : L.side i v = t := (L.same i x v hx'.1 hl hv).symm.trans hx'.2
        have hne : v ≠ x := fun e => irr x (e ▸ hv)
        exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl
          (Finset.mem_erase.mpr ⟨hne,(mem_sideInterior L i t v).mpr ⟨hl,ht'⟩⟩))))
    have hs : ({y,z,w} : Finset V) ⊆ (S.erase x ∪ A) ∪ B := by
      intro v hv
      apply H v ((hn v).mpr ?_)
      simpa using hv
    have h3 : ({y,z,w} : Finset V).card = 3 := by simp [hyz,hyw,hzw]
    have hcA : A.card = ia x := by by_cases h : x = a <;> simp [A,ia,h]
    have hcB : B.card = ib x := by by_cases h : x = b <;> simp [B,ib,h]
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_union_le (S.erase x ∪ A) B
    have h4 := Finset.card_union_le (S.erase x) A
    rw [h3] at h1
    rw [Finset.card_erase_of_mem hx,hcA] at h4
    rw [hcB] at h2
    omega
  have sumA : ∑ x ∈ S, ia x = 1 := by simp [ia,haS]
  have sumB : ∑ x ∈ S, ib x = 1 := by simp [ib,hbS]
  have H := Finset.sum_le_sum (s := S) bs
  simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,sumA,sumB] at H
  change 4 ≤ S.card
  by_contra! h
  have hcase : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcase with e|e|e <;> rw [e] at H <;> omega

end
end CP07V97.AM11

#print axioms CP07V97.AM11.sideInterior_card_ge_four
