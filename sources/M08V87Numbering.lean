import M08V87MaskEncoding
import M08V87BipolarLabels
import M08V88BuildPartition

open TIR2.V57.Geometry TIR2.V80 TIR2.V88.Separators
namespace TIR2.V87.NetworkOpening

noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E}
variable {s t : V} {q : E}
variable (ell : Labels G s t q) (hst : s ≠ t) (he : G.ends q = {s,t})

private theorem opposite_exists (v : V) (i : Fin 3) :
    ∃ w, v ≠ w ∧ G.ends (ell.edge v i).val = {v,w} := by
  let e := (ell.edge v i).val
  have hv := (mem_ports G v e).mp (ell.edge v i).property
  have hp := Finset.card_erase_of_mem hv
  rw [G.loopless] at hp
  obtain ⟨w,hwv,hwe⟩ := (show ∃ w, w ∈ (G.ends e).erase v from
    Finset.card_pos.mp (by omega)).imp fun _ h => Finset.mem_erase.mp h
  refine ⟨w,hwv.symm,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨hv,Finset.singleton_subset_iff.mpr hwe⟩
  · simp [G.loopless,hwv.symm]

def numbering : Numbering (adj := Adjacent G) where
  nbr := fun v i => (opposite_exists ell v i).choose
  inject := by
    intro v i j h
    have hi := (opposite_exists ell v i).choose_spec
    have hj := (opposite_exists ell v j).choose_spec
    apply (ell.edge v).injective
    apply Subtype.ext
    apply G.simple
    exact hi.2.trans ((congrArg (fun x => ({v,x}:Finset V)) h).trans hj.2.symm)
  adjNbr := by
    intro v w
    constructor
    · rintro ⟨hv,e,hw⟩
      let g : {e' : E // e' ∈ ports G v} := ⟨e, (mem_ports G v _).mpr (by simp [hw])⟩
      let i := (ell.edge v).symm g
      have hh := congrArg Subtype.val ((ell.edge v).apply_symm_apply g)
      change (ell.edge v i).val = e at hh
      refine ⟨i,?_⟩
      have h := (opposite_exists ell v i).choose_spec
      have E1 : G.ends e = {v,(opposite_exists ell v i).choose} := (congrArg G.ends hh).symm.trans h.2
      have H : ({v,(opposite_exists ell v i).choose} : Finset V) = {v,w} := E1.symm.trans hw
      have hmem : (opposite_exists ell v i).choose ∈ ({v,w} : Finset V) := H ▸ (by simp)
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left h.1.symm)
    · rintro ⟨i,rfl⟩
      have hi := (opposite_exists ell v i).choose_spec
      exact ⟨hi.1,_,hi.2⟩

theorem numbering_ends (v : V) (i : Fin 3) :
    G.ends (ell.edge v i).val = {v,(numbering ell).nbr v i} :=
  (opposite_exists ell v i).choose_spec.2

theorem numbering_unique_edge {v w : V} {i j : Fin 3}
    (hi : (numbering ell).nbr v i = w) (hj : (numbering ell).nbr w j = v) :
    (ell.edge v i).val = (ell.edge w j).val := by
  apply G.simple
  rw [numbering_ends ell v i, numbering_ends ell w j,hi,hj,Finset.pair_comm]

include he in
theorem numbering_terminal_left : (numbering ell).nbr s 0 = t := by
  have hx := numbering_ends ell s 0
  rw [ell.port_left,he] at hx
  have hn := (opposite_exists ell s 0).choose_spec.1
  have hh : (numbering ell).nbr s 0 ∈ ({s,t} : Finset V) := hx.symm ▸ (by simp)
  exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hh).resolve_left hn.symm)

include he in
theorem numbering_terminal_right : (numbering ell).nbr t 0 = s := by
  have hx := numbering_ends ell t 0
  rw [ell.port_right,he,Finset.pair_comm] at hx
  have hn := (opposite_exists ell t 0).choose_spec.1
  have hh : (numbering ell).nbr t 0 ∈ ({t,s} : Finset V) := hx.symm ▸ (by simp)
  exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hh).resolve_left hn.symm)

include ell in
theorem network_cubic : Cubic (Adjacent G) := by
  intro u
  let N := numbering ell
  refine ⟨N.nbr u 0,N.nbr u 1,N.nbr u 2,
    fun h => (by decide : (0 : Fin 3) ≠ 1) (N.inject u h),
    fun h => (by decide : (0 : Fin 3) ≠ 2) (N.inject u h),
    fun h => (by decide : (1 : Fin 3) ≠ 2) (N.inject u h),?_⟩
  intro v
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (N.adjNbr _ _).mp h
    fin_cases i
    · exact .inl hi.symm
    · exact .inr (.inl hi.symm)
    · exact .inr (.inr hi.symm)
  · rintro (rfl|rfl|rfl)
    · exact adjPort N _ 0
    · exact adjPort N _ 1
    · exact adjPort N _ 2

def singletonSplit {u v : V} (h : SplitEdge (Adjacent G) u v) :
    SplitSpec (I := Unit) (Adjacent G) where
  left := fun _ => u
  right := fun _ => v
  distinct := fun _ => h.1.1
  edge := fun _ => h
  disjoint := fun _ _ _ _ _ => Subsingleton.elim _ _

theorem mask_flag_convert : ∀ (m : TIR2.Amigo05.V70.Mask) (i : Fin 3),
    flag (maskOf (hasPoint m)) i = if TIR2.Amigo05.V70.flagAt m i then 1 else 0 := by
  decide

end
end TIR2.V87.NetworkOpening
