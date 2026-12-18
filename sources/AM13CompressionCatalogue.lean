import AM13Reindex
import CP07V99Singleton

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11
open TIR2.V87.AM13
open TIR2.V80 TIR2.V88.Separators

namespace TIR2.AM13.Compression
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

theorem biconn_iff_deleteConnected : Biconn (Adjacent G) ↔ DeleteConnected G := by
  classical
  constructor
  · intro bc u Q hQ ⟨x,hx⟩ ⟨y,hy,hyQ⟩
    by_contra hn
    apply hyQ
    apply reach_closed (Adjacent G) (bc u x y (fun h => hQ (h ▸ hx)) hy) hx
    intro a b hab ha
    by_contra hb
    obtain ⟨e,he⟩ := hab.2.2.2
    exact hn ⟨e,a,b,ha,hb,hab.2.1,by simp [he],by simp [he]⟩
  · intro h u x y hx hy
    by_contra hno
    let Q := Finset.univ.filter (fun z => z ≠ u ∧ Relation.ReflTransGen (Link (Adjacent G) (fun v => v ≠ u)) x z)
    have memQ (z : V) : z ∈ Q ↔ z ≠ u ∧ Relation.ReflTransGen (Link (Adjacent G) (fun v => v ≠ u)) x z := by
      simp [Q]
    have hux : u ∉ Q := fun hmem => ((memQ u).mp hmem).1 rfl
    have hQ : Q.Nonempty := ⟨x,(memQ x).mpr ⟨hx,.refl⟩⟩
    have hyQ : y ∉ Q := fun hmem => hno ((memQ y).mp hmem).2
    obtain ⟨e,a,b,ha,hb,hbu,hae,hbe⟩ := h u Q hux hQ ⟨y,hy,hyQ⟩
    have hab : a ≠ b := fun he => hb (he ▸ ha)
    have he : G.ends e = {a,b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨hae,Finset.singleton_subset_iff.mpr hbe⟩
      · simp [G.loopless,hab]
    obtain ⟨hau,hPath⟩ := (memQ a).mp ha
    exact hb ((memQ b).mpr ⟨hbu,hPath.tail ⟨hau,hbu,hab,e,he⟩⟩)

theorem physical_compression_bounds (S : Finset V) (bc : Biconn (Adjacent G)) (hk : 2 ≤ S.card) :
    S.card + (inside G S).card + Fintype.card (Components G S) ≤ (5 * S.card) / 2 ∧
    Fintype.card (CompressedOcc G S) ≤ (11 * S.card) / 2 := by
  classical
  have H := component_count_bound G S (biconn_iff_deleteConnected.mp bc) hk
  have hd := local_double_count G S
  have H' := compressed_size_bounds H (by omega)
  simpa [CompressedOcc,Fintype.card_sum,Fintype.card_prod,mul_comm] using H'

theorem physical_singleton_circuits (q : E) {s t : V} (hst : s ≠ t) (he : G.ends q = {s,t})
    (bc : Biconn (Adjacent G)) (v : V) (m : V → Mask)
    (hs : OnlyStars ({v} : Finset V) m) :
    IsLiteralCircuit L (toPointSet m) ↔ m = singleTrio v ∨ m = fun _ => TIR2.Amigo05.V70.starMask := by
  constructor
  · intro H
    exact single_changed_circuit L (biconn_iff_deleteConnected.mp bc) v
      ((literalCircuit_iff_minimal L m).mp H) hs
  · rintro (rfl|rfl)
    · exact (literalCircuit_iff_minimal L _).mpr (singleTrio_minimal L v)
    · apply (literalCircuit_iff_minimal L _).mpr
      have A : s ∈ G.ends q := by simp [he]
      have B : t ∈ G.ends q := by simp [he]
      have H := arbitrary_canonical_open_circuit L q hst he bc none
      exact closeMinimal L q hst he _ H ((halfAt_stars L s q A).trans (halfAt_stars L t q B).symm)

#print axioms biconn_iff_deleteConnected
#print axioms physical_compression_bounds
#print axioms physical_singleton_circuits
end TIR2.AM13.Compression
