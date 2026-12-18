import TIR3PathGeometry
import TIR3StarGeometry

open scoped Classical
open TIR2.V88.Separators TIR3.TreeRegionGeometry

namespace TIR3.RegionRelabel

variable {X Y : Type*} [Fintype X] [Fintype Y] {T : SimpleGraph X} {U : SimpleGraph Y}

def relabel (e : T ≃g U) (r : Region T) : Region U := by
  let W := r.val.map e.toEquiv.toEmbedding
  have mem (x : X) : e x ∈ W ↔ x ∈ r.val := by change e.toEquiv.toEmbedding x ∈ W ↔ _; simp [W]; exact Iff.of_eq (congrArg (· ∈ r.val) (e.symm_apply_apply x))
  refine ⟨W,Finset.Nonempty.map r.property.1,?_⟩
  intro u v hu hv
  obtain ⟨a,rfl⟩ := e.surjective u
  obtain ⟨b,rfl⟩ := e.surjective v
  have H := r.property.2 a b ((mem a).mp hu) ((mem b).mp hv)
  clear hv hu
  induction H with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨(mem _).mpr h.1,(mem _).mpr h.2.1,e.map_rel_iff.mpr h.2.2⟩

theorem relabel_inv (e : T ≃g U) (r : Region T) : relabel e.symm (relabel e r) = r := by
  apply Subtype.ext
  ext x
  change x ∈ (r.val.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding ↔ _
  rw [Finset.map_map]
  have H : e.toEquiv.toEmbedding.trans e.symm.toEquiv.toEmbedding = Function.Embedding.refl X := by
    ext x
    exact e.symm_apply_apply x
  simp [H]

theorem card_relabel (e : T ≃g U) : Fintype.card (Region T) = Fintype.card (Region U) :=
  Fintype.card_congr ⟨relabel e,relabel e.symm,relabel_inv e,relabel_inv e.symm⟩

theorem dimension_relabel (e : T ≃g U) :
    Module.finrank ℝ (vectorSpan ℝ (Q T)) = Module.finrank ℝ (vectorSpan ℝ (Q U)) := by
  rw [region_dimension,region_dimension,card_relabel e,Fintype.card_congr e.toEquiv]

end TIR3.RegionRelabel

#print axioms TIR3.RegionRelabel.dimension_relabel
