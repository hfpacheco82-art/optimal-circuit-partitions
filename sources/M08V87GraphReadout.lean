import M08V87Literal
import M08V88Graph

open TIR2.V57.Geometry TIR2.V80

namespace TIR2.V87
namespace NetworkOpening

noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)
variable (s t : V) (q : E)

/-- The edge coordinate table in the literal network; index zero is the
chosen minority (the opened edge at either port). -/
structure Labels where
  edge : ∀ v : V, Fin 3 ≃ {e : E // e ∈ ports G v}
  port_left : (edge s 0).1 = q
  port_right : (edge t 0).1 = q

variable {G s t q} (ell : Labels G s t q) (hst : s ≠ t) (he : G.ends q = {s,t})

private def mated (v : V) (i : Fin 3) (w : V) (j : Fin 3) : Prop :=
  v ≠ w ∧ (ell.edge v i).val = (ell.edge w j).val ∧ (ell.edge v i).val ≠ q

private theorem eq_ends {e : E} {u v : V} (hu : u ∈ G.ends e) (hv : v ∈ G.ends e)
    (huv : u ≠ v) : G.ends e = {u,v} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩
  · simp [G.loopless,huv]

private theorem label_incident (u : V) (i : Fin 3) : u ∈ G.ends (ell.edge u i).val :=
  (mem_ports G u _).mp (ell.edge u i).property

private theorem mated_edges {u i v j} (h : mated ell u i v j) :
    G.ends (ell.edge u i).val = {u,v} :=
  eq_ends (label_incident ell u i) (h.2.1.symm ▸ label_incident ell v j) h.1

private theorem mate_exists_iff (v : V) (i : Fin 3) :
    (∃ w j, mated ell v i w j) ↔ (ell.edge v i).val ≠ q := by
  constructor
  · rintro ⟨w,j,h⟩
    exact h.2.2
  · intro hn
    let e := (ell.edge v i).val
    have hv : v ∈ G.ends e := label_incident ell v i
    have hh := Finset.card_erase_of_mem hv
    rw [G.loopless] at hh
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.ends e).erase v).card)
    obtain ⟨hnv,hw⟩ := Finset.mem_erase.mp hw
    let j := (ell.edge w).symm ⟨e, (mem_ports G w _).mpr hw⟩
    have hj : (ell.edge w j).val = e := congrArg Subtype.val ((ell.edge w).apply_symm_apply _)
    exact ⟨w,j,hnv.symm,hj.symm,hn⟩

include he

private theorem terminalLabel_iff (v : V) (i : Fin 3) :
    (ell.edge v i).val = q ↔ i = 0 ∧ (v = s ∨ v = t) := by
  constructor
  · intro hi
    have hv := label_incident ell v i
    rw [hi,he] at hv
    have vs : v = s ∨ v = t := by simpa using hv
    refine ⟨?_,vs⟩
    apply (ell.edge v).injective
    apply Subtype.ext
    rw [hi]
    rcases vs with rfl|rfl
    · exact ell.port_left.symm
    · exact ell.port_right.symm
  · rintro ⟨rfl,rfl|rfl⟩
    · exact ell.port_left
    · exact ell.port_right

/-- Turn the original network with its edge labels into the open
two-port incidence structure. Loops, duplicated neighbors and spurious
boundary flags are excluded by construction. -/
def incidence : OpenIncidences V where
  left := s
  right := t
  different := hst
  mate := mated ell
  symmetric := by
    intro v i w j h
    exact ⟨h.1.symm,h.2.1.symm,h.2.1 ▸ h.2.2⟩
  loopless := fun h => h.1 rfl
  uniquePartner := by
    intro v i w j w' j' h h'
    have hh := (mated_edges ell h).symm.trans (mated_edges ell h')
    have hj : w ∈ ({v,w'} : Finset V) := hh ▸ (by simp : w ∈ ({v,w} : Finset V))
    have hj' : w = w' := Finset.mem_singleton.mp ((Finset.mem_insert.mp hj).resolve_left h.1.symm)
    subst w'
    exact ⟨rfl, (ell.edge w).injective (Subtype.ext (h.2.1.symm.trans h'.2.1))⟩
  simple := by
    intro v i w j i' j' h h'
    have hh := G.simple ((mated_edges ell h).trans (mated_edges ell h').symm)
    exact ⟨(ell.edge v).injective (Subtype.ext hh), (ell.edge w).injective
      (Subtype.ext (h.2.1.symm.trans (hh.trans h'.2.1)))⟩
  ports := by
    intro v i
    rw [mate_exists_iff,not_not,terminalLabel_iff ell he]

theorem capAdj_iff (u v : V) : (incidence ell hst he).capAdj u v ↔ Adjacent G u v := by
  constructor
  · intro h
    rcases h with ⟨i,j,hij⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hij.1,_,mated_edges ell hij⟩
    · exact ⟨hst,q,he⟩
    · exact adjacent_symm G ⟨hst,q,he⟩
  · rintro ⟨huv,e,hev⟩
    by_cases h : e = q
    · subst e
      have hu : u ∈ ({s,t} : Finset V) := by rw [← he,hev]; simp
      have hv : v ∈ ({s,t} : Finset V) := by rw [← he,hev]; simp
      have huu : u = s ∨ u = t := by simpa using hu
      have hvv : v = s ∨ v = t := by simpa using hv
      rcases huu with rfl|rfl <;> rcases hvv with rfl|rfl
      · exact (huv rfl).elim
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
      · exact (huv rfl).elim
    · left
      have hi : e ∈ ports G u := (mem_ports _ _ _).mpr (by simp [hev])
      have hj : e ∈ ports G v := (mem_ports _ _ _).mpr (by simp [hev])
      let i := (ell.edge u).symm ⟨e,hi⟩
      let j := (ell.edge v).symm ⟨e,hj⟩
      have ei : (ell.edge u i).val = e := congrArg Subtype.val ((ell.edge u).apply_symm_apply _)
      have ej : (ell.edge v j).val = e := congrArg Subtype.val ((ell.edge v).apply_symm_apply _)
      exact ⟨i,j,huv,ei.trans ej.symm,fun heq => h (ei.symm.trans heq)⟩

theorem internal_not_terminals {u i v j} (h : (incidence ell hst he).mate u i v j) :
    ¬ ((u = s ∧ v = t) ∨ (u = t ∧ v = s)) := by
  have hedge : (ell.edge u i).val ≠ q := h.2.2
  intro hn
  apply hedge
  apply G.simple
  rw [mated_edges ell h,he]
  rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [Finset.pair_comm]

theorem puncturedConnectivity_iff (u v : V) :
    (incidence ell hst he).pointed u v ↔
      TIR2.V88.Separators.Conn (Adjacent G) (TIR2.V88.Separators.DeleteTwo u v) := by
  unfold OpenIncidences.pointed OpenIncidences.outside
    TIR2.V88.Separators.Conn TIR2.V88.Separators.Link
    TIR2.V88.Separators.DeleteTwo OpenIncidences.avoids
  simp_rw [capAdj_iff ell hst he]

/-- Singleton necessity stated on the original network, not an incidence
    surrogate with an assumed punctured-connectivity contract. -/
theorem network_literal_singleton_necessity
    (o : BipolarData (incidence ell hst he))
    (L : SelectorMasks (incidence ell hst he))
    {u i v j} (h : (incidence ell hst he).mate u i v j)
    (hs : (L.propagation o).singletonData u v i j) :
    ¬ TIR2.V88.Separators.Conn (Adjacent G) (TIR2.V88.Separators.DeleteTwo u v) := by
  rw [← puncturedConnectivity_iff ell hst he]
  exact L.literal_singleton_disconnection o hs h (internal_not_terminals ell hst he h)

omit he in
theorem label_exists (e : E) : ∃ (v : V) (i : Fin 3), (ell.edge v i).val = e := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [G.loopless]; decide : 0 < (G.ends e).card)
  let k := (ell.edge v).symm ⟨e,(mem_ports G v _).mpr hv⟩
  exact ⟨v,k,congrArg Subtype.val ((ell.edge v).apply_symm_apply _)⟩

namespace PhysicalReadout
variable (o : BipolarData (incidence ell hst he)) (L : SelectorMasks (incidence ell hst he))

def atIncidence (v : V) (i : Fin 3) : ℝ := ((L.propagation o).localMass v).excess i

theorem atIncidence_nonneg (v : V) (i : Fin 3) : 0 ≤ atIncidence ell hst he o L v i :=
  ((L.propagation o).localMass v).excess_nonneg i

theorem label_consistent {v w : V} {i j : Fin 3}
    (h : (ell.edge v i).val = (ell.edge w j).val) :
    atIncidence ell hst he o L v i = atIncidence ell hst he o L w j := by
  by_cases hvw : v = w
  · subst w
    have hij := (ell.edge v).injective (Subtype.ext h)
    rw [hij]
  by_cases hq : (ell.edge v i).val = q
  · have hi := ((terminalLabel_iff ell he v i).mp hq).1
    have hj := ((terminalLabel_iff ell he w j).mp (h.symm.trans hq)).1
    unfold atIncidence
    rw [hi,hj,((L.propagation o).localMass v).minor_excess,((L.propagation o).localMass w).minor_excess]
  · exact ((L.propagation o).onEdge (show (incidence ell hst he).mate v i w j from ⟨hvw,h,hq⟩)).2

/-- A single read per undirected physical edge, not its duplicated incidences. -/
def physical (e : E) : ℝ :=
  atIncidence ell hst he o L ((label_exists ell e).choose) ((label_exists ell e).choose_spec.choose)

theorem physical_eq {v i e} (h : (ell.edge v i).val = e) :
    physical ell hst he o L e = atIncidence ell hst he o L v i :=
  label_consistent ell hst he o L ((label_exists ell e).choose_spec.choose_spec.trans h.symm)

theorem physical_nonneg (e : E) : 0 ≤ physical ell hst he o L e :=
  atIncidence_nonneg ell hst he o L _ _

theorem physical_le_one (e : E) : physical ell hst he o L e ≤ 1 := by
  obtain ⟨v,i,h⟩ := label_exists ell e
  rw [physical_eq ell hst he o L h]
  exact (((L.propagation o).localMass v).weighted_bounds i).2

theorem opened_physical_zero : physical ell hst he o L q = 0 := by
  rw [physical_eq ell hst he o L ell.port_left]
  exact ((L.propagation o).localMass s).minor_excess

theorem physical_aggregate_iff
    (hconn : ∀ v, Relation.ReflTransGen (incidence ell hst he).adj s v) :
    (∑ e, physical ell hst he o L e) = 0 ↔ L.Canonical := by
  constructor
  · intro h
    apply L.literal_zero_excess o hconn
    intro v
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ =>
      physical_nonneg ell hst he o L e)).mp h
    exact ⟨(physical_eq ell hst he o L (rfl : (ell.edge v 1).val = _)).symm.trans
      (hh _ (Finset.mem_univ _)), (physical_eq ell hst he o L (rfl : (ell.edge v 2).val = _)).symm.trans
      (hh _ (Finset.mem_univ _))⟩
  · intro hh
    apply Finset.sum_eq_zero
    intro e _
    obtain ⟨v,i,hi⟩ := label_exists ell e
    rw [physical_eq ell hst he o L hi]
    exact L.literal_canonical_excess_zero o hh v i

theorem graph_physical_singleton_necessity {u v : V} {e : E}
    (h : G.ends e = {u,v}) (huv : u ≠ v) (hne : e ≠ q)
    (hp : 0 < physical ell hst he o L e)
    (hz : ∀ e', e' ≠ e → physical ell hst he o L e' = 0) :
    ¬ TIR2.V88.Separators.Conn (Adjacent G) (TIR2.V88.Separators.DeleteTwo u v) := by
  let i := (ell.edge u).symm ⟨e,(mem_ports G u _).mpr (by simp [h])⟩
  let j := (ell.edge v).symm ⟨e,(mem_ports G v _).mpr (by simp [h])⟩
  have hi : (ell.edge u i).val = e := congrArg Subtype.val ((ell.edge u).apply_symm_apply _)
  have hj : (ell.edge v j).val = e := congrArg Subtype.val ((ell.edge v).apply_symm_apply _)
  have he' : (incidence ell hst he).mate u i v j :=
    ⟨huv,hi.trans hj.symm,fun heq => hne (hi.symm.trans heq)⟩
  apply network_literal_singleton_necessity ell hst he o L he'
  refine ⟨?_,?_⟩
  · change 0 < atIncidence ell hst he o L u i
    rwa [← physical_eq ell hst he o L hi]
  · intro w k hw
    change atIncidence ell hst he o L w k = 0
    rw [← physical_eq ell hst he o L rfl]
    apply hz
    intro eqw
    have hh := label_incident ell w k
    rw [eqw,h] at hh
    have hf : w = u ∨ w = v := by simpa using hh
    rcases hf with heq|heq
    · subst w
      exact hw (.inl ⟨rfl,(ell.edge u).injective (Subtype.ext (eqw.trans hi.symm))⟩)
    · subst w
      exact hw (.inr ⟨rfl,(ell.edge v).injective (Subtype.ext (eqw.trans hj.symm))⟩)

end PhysicalReadout

end
end NetworkOpening
end TIR2.V87
