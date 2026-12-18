import AM13Reindex
import CP07V98Metric

open scoped BigOperators
namespace CP07V98
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable (e : Equiv.Perm Ω)

def Partition.reindex (P : Partition Ω) : Partition Ω where
  closed := P.closed.map e.finsetCongr.toEmbedding
  nonempty_piece := by
    intro C hC
    obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hC
    exact (P.nonempty_piece A hA).map
  pairwise_disjoint := by
    intro U hU V hV hUV
    obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hU
    obtain ⟨B,hB,rfl⟩ := Finset.mem_map.mp hV
    have hab : A ≠ B := fun h => hUV (congrArg e.finsetCongr h)
    have h := P.pairwise_disjoint hA hB hab
    change Disjoint A B at h
    change Disjoint (A.map e.toEmbedding) (B.map e.toEmbedding)
    rw [Finset.disjoint_left] at h ⊢
    intro x hxa hxb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hxa
    obtain ⟨b,hb,hab'⟩ := Finset.mem_map.mp hxb
    exact h ha ((e.injective hab') ▸ hb)

theorem Partition.reindex_closed_iff (P : Partition Ω) (A : Finset Ω) :
    e.finsetCongr A ∈ (P.reindex e).closed ↔ A ∈ P.closed := by
  change _ ∈ P.closed.map e.finsetCongr.toEmbedding ↔ _
  constructor
  · intro h
    obtain ⟨B,hB,hEq⟩ := Finset.mem_map.mp h
    exact (e.finsetCongr.injective hEq) ▸ hB
  · intro h
    exact Finset.mem_map.mpr ⟨A,h,rfl⟩

theorem Partition.reindex_passage (P : Partition Ω) :
    (P.reindex e).passage = e.finsetCongr P.passage := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  have H : e y ∈ (P.reindex e).closed.biUnion id ↔ y ∈ P.closed.biUnion id := by
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨C,hC,h⟩
      obtain ⟨A,rfl⟩ := e.finsetCongr.surjective C
      refine ⟨A,(P.reindex_closed_iff e A).mp hC,?_⟩
      obtain ⟨a,ha,hay⟩ := Finset.mem_map.mp h
      exact (e.injective hay) ▸ ha
    · rintro ⟨A,hA,hy⟩
      exact ⟨e.finsetCongr A,(P.reindex_closed_iff e A).mpr hA,Finset.mem_map.mpr ⟨y,hy,rfl⟩⟩
  have HY (A : Finset Ω) : e y ∈ e.finsetCongr A ↔ y ∈ A := by
    constructor
    · intro h
      obtain ⟨a,ha,hEq⟩ := Finset.mem_map.mp h
      exact (e.injective hEq) ▸ ha
    · intro h
      exact Finset.mem_map.mpr ⟨y,h,rfl⟩
  rw [HY]
  simp only [Partition.passage,Finset.mem_compl,H]

theorem Partition.reindex_count (P : Partition Ω) (H : Finset Ω) :
    (P.reindex e).count (e.finsetCongr H) = P.count H := by
  unfold Partition.count CP05Walsh.reading
  rw [← e.finsetCongr.sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  have E : ((e.finsetCongr H) ∩ (e.finsetCongr A)).card = (H ∩ A).card := by
    change (H.map e.toEmbedding ∩ A.map e.toEmbedding).card = _
    rw [← Finset.map_inter,Finset.card_map]
  rw [E]
  unfold Partition.mass
  rw [show (if e.finsetCongr A ∈ (P.reindex e).closed then (1:ℝ) else 0) =
    (if A ∈ P.closed then 1 else 0) from if_congr (P.reindex_closed_iff e A) rfl rfl]

theorem radius_reindex (P Q : Partition Ω) :
    radius (P.reindex e) (Q.reindex e) = radius P Q := by
  apply le_antisymm
  · apply radius_le
    intro H
    obtain ⟨H,rfl⟩ := e.finsetCongr.surjective H
    rw [P.reindex_count e H,Q.reindex_count e H]
    exact abs_le_radius P Q H
  · apply radius_le
    intro H
    rw [← P.reindex_count e H,← Q.reindex_count e H]
    exact abs_le_radius _ _ _

#print axioms Partition.reindex_passage
#print axioms Partition.reindex_count
#print axioms radius_reindex
end
end CP07V98
