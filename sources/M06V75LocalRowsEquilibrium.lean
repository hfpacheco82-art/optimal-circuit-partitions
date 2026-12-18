import M06V75LocalRows
import M06V77Normalization
import M06V77CyclePairs

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V75
open M06.V77

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

theorem equilibrium_complete_cycle_pairs {r : V → ℝ} (D : CycleEquilibrium G r)
    {n : ℕ} (size : n=3 ∨ n=4) (v : Fin (n+1) → V) (edge : Fin (n+1) → E)
    (ends : ∀ i, G.ends (edge i) = {v i,v (i+1)})
    (anchor : Finset V) (hanchor : anchor ∈ D.supports) (hpos : 0 < D.mass anchor)
    (han : ∀ i, v i∈anchor)
    (classify : ∀ S∈D.supports, 0<D.mass S →
      (∀ i, v i ∈ S) ∨
      (((Finset.univ : Finset (Fin (n+1))).filter (fun i => v i ∈ S)).card ≤ 3 ∧
        ∀ i, v i ∈ S → v (i-1) ∈ S ∨ v (i+1) ∈ S)) :
    ∀ i, ∃ S∈D.supports, 0<D.mass S ∧ ∀ j, v j∈S ↔ j=i ∨ j=i+1 := by
  obtain ⟨tag,hwhole,hrow⟩ :=
    exists_labelled_catalogue D.supports D.mass v size anchor han classify
  have H := complete_pairs_of_cycle_data G D.supports D.mass D.nonnegative
    tag v edge ends size hrow D.unit (D.coverage (v 0)) anchor hanchor hpos hwhole
  intro i
  obtain ⟨S,hs,hS,hT⟩ := H i
  exact ⟨S,hs,hS,fun j => by simpa [hT,onCycle] using hrow S hs hS j⟩

theorem equilibrium_labelled_classification {r : V → ℝ} (D : CycleEquilibrium G r)
    (hr : ∀ v, 0<r v) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    {n : ℕ} (size : n=3 ∨ n=4) (v : Fin (n+1) ↪ V) (edge : Fin (n+1) → E)
    (ends : ∀ i, G.ends (edge i) = {v i,v (i+1)})
    (anchor : Finset V) (hanchor : saturated G r anchor) (hdeg : ∀ w∈anchor,deg G anchor w=2)
    (han : anchor = Finset.univ.image v) :
    ∀ S∈D.supports, 0<D.mass S →
      (∀ i, v i ∈ S) ∨
      (((Finset.univ : Finset (Fin (n+1))).filter (fun i => v i ∈ S)).card ≤ 3 ∧
        ∀ i, v i ∈ S → v (i-1) ∈ S ∨ v (i+1) ∈ S) := by
  classical
  have ha (i : Fin (n+1)) : v i ∈ anchor := by rw [han]; simp
  have prev : ∀ i : Fin (n+1), i-1+1=i := by rcases size with rfl|rfl; exact prev4; exact prev5
  have distinct : ∀ i : Fin (n+1), i-1 ≠ i+1 := by rcases size with rfl|rfl <;> decide
  have prevDistinct : ∀ i : Fin (n+1), i-1 ≠ i := by rcases size with rfl|rfl <;> decide
  have sides (i : Fin (n+1)) :
      inside G anchor ∩ ports G (v i) = {edge (i-1), edge i} := by
    have ep : G.ends (edge (i-1)) = {v (i-1),v i} := by rw [ends,prev]
    have hp : edge (i-1) ∈ inside G anchor ∩ ports G (v i) :=
      Finset.mem_inter.mpr ⟨(mem_inside_iff_endpoints G).mpr (by rw [ep]; exact Finset.insert_subset_iff.mpr ⟨ha _,Finset.singleton_subset_iff.mpr (ha _)⟩),
        (mem_ports G _ _).mpr (by simp [ep])⟩
    have hn : edge i ∈ inside G anchor ∩ ports G (v i) :=
      Finset.mem_inter.mpr ⟨(mem_inside_iff_endpoints G).mpr (by rw [ends]; exact Finset.insert_subset_iff.mpr ⟨ha _,Finset.singleton_subset_iff.mpr (ha _)⟩),
        (mem_ports G _ _).mpr (by simp [ends])⟩
    have ed : edge (i-1) ≠ edge i := by
      intro he
      have hh : v (i-1) ∈ G.ends (edge i) := by rw [← he,ep]; simp
      simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hh
      exact hh.elim (fun h => prevDistinct i (v.injective h)) (fun h => distinct i (v.injective h))
    symm
    apply Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,hp,hn])
    change deg G anchor (v i) ≤ _
    rw [hdeg (v i) (ha i),Finset.card_insert_of_not_mem (by simpa using ed)]
    simp
  intro S hs hp
  by_cases he : S=anchor
  · exact Or.inl (fun i => he.symm ▸ ha i)
  right
  have img : ((Finset.univ.filter (fun i => v i ∈ S)).image v) = anchor∩S := by
    ext x
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,han]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
  have hcard : (Finset.univ.filter (fun i => v i ∈ S)).card = (anchor∩S).card := by
    rw [← img,Finset.card_image_of_injective _ v.injective]
  refine ⟨?_,?_⟩
  · rw [hcard]
    by_cases hI : (anchor∩S).Nonempty
    · have h := (positive_cycle_pair G r hr budget anchor S hanchor (D.sat S hs)
        hdeg (D.cycleDegree S hs hp) (Ne.symm he) hI).1
      rcases h with ⟨hh,_⟩|⟨hh,_⟩ <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI,Finset.card_empty]
      omega
  · intro i hi
    have hd := inter_degree_positive G anchor S hanchor.1 (D.sat S hs).1
      (v := v i) (Finset.mem_inter.mpr ⟨ha i,hi⟩)
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by change 0<deg G (anchor∩S) (v i); omega)
    have hinside := (Finset.mem_inter.mp he).1
    have hport := (Finset.mem_inter.mp he).2
    have hmem : e ∈ ({edge (i-1), edge i} : Finset E) := by
      rw [← sides]
      exact Finset.mem_inter.mpr ⟨internal_mono G Finset.inter_subset_left hinside,hport⟩
    have hsub := (mem_inside_iff_endpoints G).mp (internal_mono G Finset.inter_subset_right hinside)
    rcases Finset.mem_insert.mp hmem with he | he
    · rw [he,ends,prev] at hsub
      exact Or.inl (hsub (by simp))
    · rw [Finset.mem_singleton.mp he,ends] at hsub
      exact Or.inr (hsub (by simp))

theorem equilibrium_complete_cycle_pairs_labelled {r : V → ℝ} (D : CycleEquilibrium G r)
    (hr : ∀ v,0<r v) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    {n : ℕ} (size : n=3 ∨ n=4) (v : Fin (n+1) ↪ V) (edge : Fin (n+1) → E)
    (ends : ∀ i, G.ends (edge i) = {v i,v (i+1)})
    (anchor : Finset V) (hanchor : anchor ∈ D.supports) (hpos : 0 < D.mass anchor)
    (han : anchor = Finset.univ.image v) :
    ∀ i, ∃ S∈D.supports, 0<D.mass S ∧ ∀ j, v j∈S ↔ j=i ∨ j=i+1 := by
  apply equilibrium_complete_cycle_pairs G D size v edge ends anchor hanchor hpos
  · intro i; rw [han]; simp
  · exact equilibrium_labelled_classification G D hr budget size v edge ends anchor (D.sat anchor hanchor) (D.cycleDegree anchor hanchor hpos) han

theorem equilibrium_pair_on_cycle_edge {r : V → ℝ} (D : CycleEquilibrium G r)
    (hr : ∀ v,0<r v) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    {n : ℕ} (size : n=3 ∨ n=4) (v : Fin (n+1) ↪ V) (edge : Fin (n+1) → E)
    (ends : ∀ i, G.ends (edge i) = {v i,v (i+1)})
    (anchor : Finset V) (hanchor : anchor ∈ D.supports) (hpos : 0 < D.mass anchor)
    (han : anchor = Finset.univ.image v) (i : Fin (n+1)) :
    ∃ S∈D.supports, 0<D.mass S ∧ anchor ∩ S = G.ends (edge i) := by
  obtain ⟨S,hs,hS,h⟩ :=
    equilibrium_complete_cycle_pairs_labelled G D hr budget size v edge ends anchor hanchor hpos han i
  refine ⟨S,hs,hS,?_⟩
  ext x
  rw [ends,Finset.mem_inter,han]
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j,rfl⟩,hx⟩
    exact (h j).mp hx |>.imp (congrArg v) (congrArg v)
  · rintro (rfl|rfl)
    · exact ⟨⟨i,rfl⟩,(h i).mpr (Or.inl rfl)⟩
    · exact ⟨⟨i+1,rfl⟩,(h (i+1)).mpr (Or.inr rfl)⟩

#print axioms equilibrium_pair_on_cycle_edge
#print axioms equilibrium_labelled_classification
#print axioms equilibrium_complete_cycle_pairs_labelled
#print axioms equilibrium_complete_cycle_pairs
end M06.V75
