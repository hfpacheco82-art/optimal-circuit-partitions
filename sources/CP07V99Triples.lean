import CP07V99Census
import CP07V99Cross

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (S : Finset V)

noncomputable def componentTriple (a : Fin 3 ≃ {v : V // v ∈ S}) (q : Components G S) : Group :=
  ((componentPorts G S q (a 0).val).card,
   (componentPorts G S q (a 1).val).card,
   (componentPorts G S q (a 2).val).card)

def positiveCoordinates (g : Group) : Nat :=
  (if g.1 > 0 then 1 else 0) + (if g.2.1 > 0 then 1 else 0) +
    (if g.2.2 > 0 then 1 else 0)

theorem mem_groups_iff (g : Group) :
    g ∈ groups ↔ g.1 < 4 ∧ g.2.1 < 4 ∧ g.2.2 < 4 ∧ 2 ≤ positiveCoordinates g := by
  obtain ⟨a,b,c⟩ := g
  simp [groups,positiveCoordinates,List.mem_flatMap,List.mem_range]
  aesop

theorem componentTriple_valid (conn : DeleteConnected G)
    (a : Fin 3 ≃ {v : V // v ∈ S}) (q : Components G S) :
    componentTriple G S a q ∈ groups := by
  have H := Fintype.card_congr a
  simp only [Fintype.card_coe,Fintype.card_fin] at H
  rw [mem_groups_iff]
  refine ⟨Nat.lt_succ_of_le (componentPorts_card_le G S q (a 0).val),
    Nat.lt_succ_of_le (componentPorts_card_le G S q (a 1).val),
    Nat.lt_succ_of_le (componentPorts_card_le G S q (a 2).val),?_⟩
  obtain ⟨x,hx,y,hy,hxy,hpx,hpy⟩ := component_counts_positive_twice G S conn (by omega) q
  obtain ⟨i,hi⟩ := a.surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := a.surjective ⟨y,hy⟩
  have hn : i ≠ j := by
    intro E
    apply hxy
    exact congrArg Subtype.val (hi.symm.trans (E ▸ hj))
  have A : 0 < (componentPorts G S q (a i).val).card := by simpa [hi] using hpx
  have B : 0 < (componentPorts G S q (a j).val).card := by simpa [hj] using hpy
  unfold componentTriple positiveCoordinates
  fin_cases i <;> fin_cases j <;> simp_all

noncomputable def physicalTriples (a : Fin 3 ≃ {v : V // v ∈ S}) : List Group :=
  (Finset.univ : Finset (Components G S)).toList.map (componentTriple G S a)

theorem physicalTriples_supported (conn : DeleteConnected G)
    (a : Fin 3 ≃ {v : V // v ∈ S}) :
    ∀ g ∈ physicalTriples G S a, g ∈ groups := by
  intro g hg
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
  exact componentTriple_valid G S conn a q

theorem census_map {α : Type*} (ls : List α) (f : α → Group) :
    groupCensus (ls.map f) =
      ((ls.map fun i => (f i).1).sum,(ls.map fun i => (f i).2.1).sum,
        (ls.map fun i => (f i).2.2).sum) := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simp [groupCensus,ih]

theorem physicalTriples_exact (a : Fin 3 ≃ {v : V // v ∈ S}) :
    groupCensus (physicalTriples G S a) =
      (3 - (internalPorts G S (a 0).val).card,
       3 - (internalPorts G S (a 1).val).card,
       3 - (internalPorts G S (a 2).val).card) := by
  unfold physicalTriples
  rw [census_map]
  simp only [componentTriple,Finset.sum_map_toList]
  rw [quotient_census G S (a 0).val (a 0).property,
    quotient_census G S (a 1).val (a 1).property,
    quotient_census G S (a 2).val (a 2).property]

end TIR2.CP07.V99
