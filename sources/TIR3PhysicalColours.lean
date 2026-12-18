import AM13Colour
import CP07V99CoverLift
import CP07V99Boundary
import M05V70Conservation

open Finset
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge TIR2.CP07.V99
open TIR2.AM13.Colour

/- The per-vertex proofs are adapted from AM13ColourPhysical. The three-vertex
   indexing is removed: selected vertices are the actual subtype of S. -/
namespace TIR3.PhysicalColours
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (S : Finset V)

theorem port_ends (v : V) (i : Fin 3) : v ∈ G.ends (L.port v i) :=
  (mem_ports G _ _).mp (by rw [← L.onboard]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem second_end {e : E} {v : V} (hv : v ∈ G.ends e) :
    ∃ x ∈ G.ends e, x ≠ v := by
  have H := card_erase_of_mem hv
  rw [G.loopless] at H
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < ((G.ends e).erase v).card)
  exact ⟨x,(mem_erase.mp hx).2,(mem_erase.mp hx).1⟩

variable (d : C → CompressedData (G := G) S)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))
variable (ht : ∀ c (v : {x : V // x ∈ S}), reconstruct S (d c) ≠ singleTrio v.val)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
include cv

noncomputable def owner (p : CompressedOcc G S) : C := (cv p).exists.choose
noncomputable def localOwner (v : {x : V // x ∈ S}) (j : Fin 4) : C := owner S d cv (.inl (v,j))

theorem owner_spec (p : CompressedOcc G S) (c : C) :
    dataBit S (d c) p = true ↔ owner S d cv p = c := by
  have h := (cv p).exists.choose_spec
  obtain ⟨z,hz,hu⟩ := cv p
  exact ⟨fun H => (hu _ h).trans (hu _ H).symm,fun H => H ▸ h⟩

theorem local_active_eq (v : {x : V // x ∈ S}) (i : Fin 3) (c : C) :
    c ∈ active (localOwner S d cv v) i ↔ flagAt (d c |>.1 (v)) i = true := by
  let w := localOwner S d cv v
  have eq : (row i).filter (fun j => w j = c) = (row i).filter (fun j => selected (d c |>.1 (v)) j) := by
    ext j
    simp only [mem_filter]
    exact and_congr_right (fun _ => (owner_spec S d cv (.inl (v,j)) c).symm)
  rw [active,mem_filter,eq,row_flag]
  refine ⟨And.right,fun H => ⟨?_,H⟩⟩
  have hn : ((row i).filter (fun j => selected (d c |>.1 (v)) j)).Nonempty := by
    apply card_pos.mp
    have ⟨k,hk⟩ := (row_flag _ _).mpr H
    omega
  obtain ⟨j,hj⟩ := hn
  exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,(owner_spec S d cv (.inl (v,j)) c).mp (mem_filter.mp hj).2⟩

theorem active_on_edge (v : {x : V // x ∈ S}) (i : Fin 3) (c : C) :
    c ∈ active (localOwner S d cv v) i ↔ L.port v.val i ∈ localActive L (reconstruct S (d c)) v.val := by
  rw [local_active_eq,mem_localActive_flag,reconstruct,dif_pos v.property]
omit cv in
include hc in
theorem coherent_data (c : C) : coherent L (reconstruct S (d c)) :=
  ((literalCircuit_iff_minimal ..).mp (hc c)).1

include hc in
theorem outside_active (v : {x : V // x ∈ S}) (i : Fin 3) (x : OutsidePoint S)
    (hx : x.val ∈ G.ends (L.port v.val i)) (c : C) :
    c ∈ active (localOwner S d cv v) i ↔ owner S d cv (.inr (Quot.mk _ x)) = c := by
  obtain ⟨j,hj⟩ := port_onto L x.val _ ((mem_ports G _ _).mpr hx)
  rw [active_on_edge]
  have H := coherent_data L S d hc c _ _ (port_ends L _ _) _ hx
  refine H.trans ?_
  rw [← hj,mem_localActive_flag,reconstruct,dif_neg x.property,flagAt_starMask]
  cases x
  exact owner_spec S d cv (.inr (Quot.mk _ ⟨_,_⟩)) c

include hc ht in
theorem active_somewhere (v : {x : V // x ∈ S}) (c : C)
    (hp : c ∈ palette (localOwner S d cv v)) :
    ∃ i, c ∈ active (localOwner S d cv v) i := by
  obtain ⟨j,_,hj⟩ := mem_image.mp hp
  have H := (owner_spec S d cv (.inl (v,j)) c).mpr hj
  change selected ((d c).1 (v)) j = true at H
  have hm : minimal L (reconstruct S (d c)) := (literalCircuit_iff_minimal ..).mp (hc c)
  have hn : reconstruct S (d c) v.val ≠ zeroMask := by
    intro N
    rw [reconstruct,dif_pos v.property] at N
    rw [N] at H
    fin_cases j <;> contradiction
  by_contra! h
  have ht0 : t (reconstruct S (d c) v.val) = 0 := by
    rw [reconstruct,dif_pos v.property,row_count]
    apply sum_eq_zero
    intro i _
    have hi := fun H => h i ((local_active_eq S d cv v i c).mpr H)
    rw [Bool.eq_false_iff.mpr hi]
    rfl
  exact ht c v (isolated_nonempty_forces_trio L _ hm _ hn ht0)

include hc in
theorem internal_transfer (u v : {x : V // x ∈ S}) (i j : Fin 3)
    (he : L.port u.val i = L.port v.val j) :
    active (localOwner S d cv u) i = active (localOwner S d cv v) j := by
  ext c
  rw [active_on_edge L,active_on_edge L,he]
  exact coherent_data L S d hc c _ _ (he ▸ port_ends L _ _) _ (port_ends L _ _)

include hc in
theorem exterior_singleton (v : {x : V // x ∈ S}) (i : Fin 3) (x : OutsidePoint S)
    (he : x.val ∈ G.ends (L.port v.val i)) :
    active (localOwner S d cv v) i = {owner S d cv (.inr (Quot.mk _ x))} := by
  ext c
  rw [outside_active L S d hc cv v i x he c,mem_singleton,eq_comm]


include hc in
theorem outer_twice (conn : DeleteConnected G) (hS : 2 ≤ S.card)
    (q : Components G S) (c : C)
    (hq : owner S d cv (.inr q) = c) :
    ∃ u v, u ≠ v ∧ c ∈ palette (localOwner S d cv u) ∧ c ∈ palette (localOwner S d cv v) := by
  obtain ⟨e,f,x,y,u,v,huv,_,hx,hy,hu,hv,hxe,hue,hyf,hvf⟩ :=
    comp_boundary_two_distinct G S conn hS q
  have reach (w : {x : V // x ∈ S}) (z : V) (g : E) (hw : w.val ∈ G.ends g)
      (hz : z ∈ componentVerts G S q) (hzg : z ∈ G.ends g) :
      c ∈ palette (localOwner S d cv w) := by
    obtain ⟨out,hout⟩ := (mem_componentVerts G S q z).mp hz
    obtain ⟨p,hp⟩ := port_onto L w.val g ((mem_ports G _ _).mpr hw)
    apply active_subset _ p
    rw [outside_active L S d hc cv w p ⟨z,out⟩ (hp.symm ▸ hzg) c,hout]
    exact hq
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,fun h => huv (congrArg Subtype.val h),
    reach ⟨u,hu⟩ x e hue hx hxe,reach ⟨v,hv⟩ y f hvf hy hyf⟩

include hc ht in
theorem every_colour_twice (conn : DeleteConnected G) (hS : 2 ≤ S.card) (c : C) :
    ∃ u v, u ≠ v ∧ c ∈ palette (localOwner S d cv u) ∧ c ∈ palette (localOwner S d cv v) := by
  have hm := (literalCircuit_iff_minimal ..).mp (hc c)
  obtain ⟨x,hx⟩ := hm.2.1
  by_cases inS : x ∈ S
  · let u : {x : V // x ∈ S} := ⟨x,inS⟩
    have hdnz : (d c).1 u ≠ zeroMask := by rwa [reconstruct,dif_pos inS] at hx
    have H : ∃ j, selected ((d c).1 u) j = true := by
      generalize (d c).1 u = m at hdnz
      rcases m with ⟨p,q,r,s⟩
      cases p <;> cases q <;> cases r <;> cases s <;> first | contradiction | decide
    obtain ⟨j,hj⟩ := H
    have hp : c ∈ palette (localOwner S d cv u) :=
      mem_image.mpr ⟨j,mem_univ _,(owner_spec S d cv (.inl (u,j)) c).mp hj⟩
    obtain ⟨i,hi⟩ := active_somewhere L S d hc ht cv u c hp
    obtain ⟨y,hy,hneq⟩ := second_end (port_ends L u.val i)
    by_cases yin : y ∈ S
    · let v : {x : V // x ∈ S} := ⟨y,yin⟩
      obtain ⟨j,hj⟩ := port_onto L v.val _ ((mem_ports G _ _).mpr hy)
      refine ⟨u,v,fun h => hneq (congrArg Subtype.val h.symm),hp,?_⟩
      apply active_subset _ j
      rw [← internal_transfer L S d hc cv u v i j hj.symm]
      exact hi
    · exact outer_twice L S d hc cv conn hS _ c
        ((outside_active L S d hc cv u i ⟨y,yin⟩ hy c).mp hi)
  · rw [reconstruct,dif_neg inS] at hx
    have H : (d c).2 (Quot.mk _ ⟨x,inS⟩) = true := by
      cases B : (d c).2 (Quot.mk _ ⟨x,inS⟩)
      · exact False.elim (hx (by rw [B]; rfl))
      · rfl
    exact outer_twice L S d hc cv conn hS _ c ((owner_spec S d cv (.inr _) c).mp H)

end TIR3.PhysicalColours

#print axioms TIR3.PhysicalColours.local_active_eq
#print axioms TIR3.PhysicalColours.active_on_edge
#print axioms TIR3.PhysicalColours.active_somewhere
#print axioms TIR3.PhysicalColours.internal_transfer
#print axioms TIR3.PhysicalColours.exterior_singleton

#print axioms TIR3.PhysicalColours.outer_twice
#print axioms TIR3.PhysicalColours.every_colour_twice
