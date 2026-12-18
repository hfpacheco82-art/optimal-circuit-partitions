import TIR3TricolourCapacity
import TIR3LocalSeparatorColours

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR3.PhysicalPortGraph TIR3.TricolourGraph TIR3.LocalSeparatorColours
namespace TIR3.PairPortLocal
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))
local notation "F" => J L q S d cv
variable (ho : ∀ (v : {x : V // x ∈ S}) (i : Fin 3),
  L.port v.val i = q → (active (colour S d cv v) i).card ≤ 1)

include hc ho in
theorem degree_one_repeated_colour [DecidableRel (F).Adj]
    (v : {x : V // x ∈ S}) (i : Fin 3) (hd : (F).degree v.val = 1)
    (hi : keep L q S d cv (L.port v.val i)) :
    colour S d cv v 3 = colour S d cv v i.castSucc ∧
      ∀ j k : Fin 3, j ≠ i → k ≠ i → j ≠ k →
        active (colour S d cv v) j = {colour S d cv v k.castSucc} ∧
          colour S d cv v k.castSucc ≠ colour S d cv v 3 ∧
          colour S d cv v j.castSucc ≠ colour S d cv v k.castSucc := by
  have large := (degree_triples L q S d cv hc ho v i).mp hi
  have hsmall := colour_degree_small L q S d cv hc ho v (by omega)
  have hl := card_le_card (active_subset (colour S d cv v) i)
  have hp : (palette (colour S d cv v)).card = 3 := by omega
  apply one_tricolour_port _ _ hp large
  intro j hj htri
  rw [J_degree L q S d cv hc ho] at hd
  obtain ⟨k,hk⟩ := card_eq_one.mp hd
  have hm (x : Fin 3) (hx : (active (colour S d cv v) x).card = 3) : x = k := by
    have H : x ∈ (univ : Finset (Fin 3)).filter (fun j => (active (colour S d cv v) j).card = 3) := mem_filter.mpr ⟨mem_univ x,hx⟩
    rw [hk] at H
    exact mem_singleton.mp H
  exact hj ((hm j htri).trans (hm i large).symm)

include hc ho in
theorem pair_common_palette [DecidableRel (F).Adj] {u v : {x : V // x ∈ S}}
    (he : (F).Adj u.val v.val)
    (hu : (F).degree u.val ≤ 2) (hv : (F).degree v.val ≤ 2) :
    palette (colour S d cv u) = palette (colour S d cv v) := by
  obtain ⟨i,hi,hov⟩ := (physical_neighbor_iff L (keep L q S d cv) u.val v.val).mp he
  have hends : v.val ∈ G.ends (L.port u.val i) := hov ▸ (other_spec L u.val i).1
  obtain ⟨j,hj⟩ := port_onto L v.val _ ((mem_ports G v.val _).mpr hends)
  have ht := (degree_triples L q S d cv hc ho u i).mp hi
  have heq := TIR3.PhysicalColours.internal_transfer L S d hc cv u v i j hj.symm
  have le₁ := active_subset (colour S d cv u) i
  have le₂ : active (colour S d cv u) i ⊆ palette (colour S d cv v) := by
    rw [heq]
    exact active_subset _ _
  have equ := eq_of_subset_of_card_le le₁ (by rw [ht]; exact colour_degree_small L q S d cv hc ho u hu)
  have eqv := eq_of_subset_of_card_le le₂ (by rw [ht]; exact colour_degree_small L q S d cv hc ho v hv)
  exact equ.symm.trans eqv

end TIR3.PairPortLocal

#print axioms TIR3.PairPortLocal.degree_one_repeated_colour
#print axioms TIR3.PairPortLocal.pair_common_palette
