import AM13Colour
import CP07V99CoverLift
import CP07V99Boundary
import M05V70Conservation

open Finset
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge TIR2.CP07.V99
namespace TIR2.AM13.Colour
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (S : Finset V)
variable (a : Fin 3 ≃ {v : V // v ∈ S})

theorem port_ends (v : V) (i : Fin 3) : v ∈ G.ends (L.port v i) :=
  (mem_ports G _ _).mp (by rw [← L.onboard]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem second_end {e : E} {v : V} (hv : v ∈ G.ends e) :
    ∃ x ∈ G.ends e, x ≠ v := by
  have H := card_erase_of_mem hv
  rw [G.loopless] at H
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < ((G.ends e).erase v).card)
  exact ⟨x,(mem_erase.mp hx).2,(mem_erase.mp hx).1⟩

theorem exterior_port (v : Fin 3) :
    ∃ i x, x ∈ G.ends (L.port (a v).val i) ∧ x ∉ S := by
  classical
  by_contra! h
  let x (i : Fin 3) := (second_end (port_ends L (a v).val i)).choose
  have hx (i : Fin 3) : x i ∈ G.ends (L.port (a v).val i) ∧ x i ≠ (a v).val :=
    (second_end (port_ends L (a v).val i)).choose_spec
  have hi : Function.Injective x := by
    intro i j hxy
    apply (L.port _).injective
    apply G.simple
    have H (k) : G.ends (L.port (a v).val k) = {(a v).val,x k} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset_iff.mpr ⟨port_ends ..,singleton_subset_iff.mpr (hx k).1⟩
      · rw [G.loopless]
        simp [(hx k).2.symm]
    rw [H,H,hxy]
  have sub : univ.image x ⊆ S.erase (a v).val := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨(hx i).2,h i _ (hx i).1⟩
  have hS : S.card = 3 := by simpa using (Fintype.card_congr a).symm
  have nh := card_le_card sub
  rw [card_image_of_injective _ hi,card_univ,card_erase_of_mem (a v).property,hS] at nh
  simp at nh

variable (d : C → CompressedData (G := G) S)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))
variable (ht : ∀ c (v : Fin 3), reconstruct S (d c) ≠ singleTrio (a v).val)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
include cv

noncomputable def owner (p : CompressedOcc G S) : C := (cv p).exists.choose
noncomputable def localOwner (v : Fin 3) (j : Fin 4) : C := owner S d cv (.inl (a v,j))

theorem owner_spec (p : CompressedOcc G S) (c : C) :
    dataBit S (d c) p = true ↔ owner S d cv p = c := by
  have h := (cv p).exists.choose_spec
  obtain ⟨z,hz,hu⟩ := cv p
  exact ⟨fun H => (hu _ h).trans (hu _ H).symm,fun H => H ▸ h⟩

theorem local_active_eq (v : Fin 3) (i : Fin 3) (c : C) :
    c ∈ active (localOwner S a d cv v) i ↔ flagAt (d c |>.1 (a v)) i = true := by
  let w := localOwner S a d cv v
  have eq : (row i).filter (fun j => w j = c) = (row i).filter (fun j => selected (d c |>.1 (a v)) j) := by
    ext j
    simp only [mem_filter]
    exact and_congr_right (fun _ => (owner_spec S d cv (.inl (a v,j)) c).symm)
  rw [active,mem_filter,eq,row_flag]
  refine ⟨And.right,fun H => ⟨?_,H⟩⟩
  have hn : ((row i).filter (fun j => selected (d c |>.1 (a v)) j)).Nonempty := by
    apply card_pos.mp
    have ⟨k,hk⟩ := (row_flag _ _).mpr H
    omega
  obtain ⟨j,hj⟩ := hn
  exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,(owner_spec S d cv (.inl (a v,j)) c).mp (mem_filter.mp hj).2⟩

theorem active_on_edge (v : Fin 3) (i : Fin 3) (c : C) :
    c ∈ active (localOwner S a d cv v) i ↔ L.port (a v).val i ∈ localActive L (reconstruct S (d c)) (a v).val := by
  rw [local_active_eq,mem_localActive_flag,reconstruct,dif_pos (a v).property]
omit cv in
include hc in
theorem coherent_data (c : C) : coherent L (reconstruct S (d c)) :=
  ((literalCircuit_iff_minimal ..).mp (hc c)).1

include hc in
theorem outside_active (v : Fin 3) (i : Fin 3) (x : OutsidePoint S)
    (hx : x.val ∈ G.ends (L.port (a v).val i)) (c : C) :
    c ∈ active (localOwner S a d cv v) i ↔ owner S d cv (.inr (Quot.mk _ x)) = c := by
  obtain ⟨j,hj⟩ := port_onto L x.val _ ((mem_ports G _ _).mpr hx)
  rw [active_on_edge]
  have H := coherent_data L S d hc c _ _ (port_ends L _ _) _ hx
  refine H.trans ?_
  rw [← hj,mem_localActive_flag,reconstruct,dif_neg x.property,flagAt_starMask]
  cases x
  exact owner_spec S d cv (.inr (Quot.mk _ ⟨_,_⟩)) c

include hc ht in
theorem active_somewhere (v : Fin 3) (c : C)
    (hp : c ∈ palette (localOwner S a d cv v)) :
    ∃ i, c ∈ active (localOwner S a d cv v) i := by
  obtain ⟨j,_,hj⟩ := mem_image.mp hp
  have H := (owner_spec S d cv (.inl (a v,j)) c).mpr hj
  change selected ((d c).1 (a v)) j = true at H
  have hm : minimal L (reconstruct S (d c)) := (literalCircuit_iff_minimal ..).mp (hc c)
  have hn : reconstruct S (d c) (a v).val ≠ zeroMask := by
    intro N
    rw [reconstruct,dif_pos (a v).property] at N
    rw [N] at H
    fin_cases j <;> contradiction
  by_contra! h
  have ht0 : t (reconstruct S (d c) (a v).val) = 0 := by
    rw [reconstruct,dif_pos (a v).property,row_count]
    apply sum_eq_zero
    intro i _
    have hi := fun H => h i ((local_active_eq S a d cv v i c).mpr H)
    rw [Bool.eq_false_iff.mpr hi]
    rfl
  exact ht c v (isolated_nonempty_forces_trio L _ hm _ hn ht0)

include hc in
theorem internal_transfer (u v : Fin 3) (i j : Fin 3)
    (he : L.port (a u).val i = L.port (a v).val j) :
    active (localOwner S a d cv u) i = active (localOwner S a d cv v) j := by
  ext c
  rw [active_on_edge L,active_on_edge L,he]
  exact coherent_data L S d hc c _ _ (he ▸ port_ends L _ _) _ (port_ends L _ _)

include hc in
theorem exterior_singleton (v : Fin 3) (i : Fin 3) (x : OutsidePoint S)
    (he : x.val ∈ G.ends (L.port (a v).val i)) :
    active (localOwner S a d cv v) i = {owner S d cv (.inr (Quot.mk _ x))} := by
  ext c
  rw [outside_active L S a d hc cv v i x he c,mem_singleton,eq_comm]

include hc in
theorem outer_twice (conn : DeleteConnected G) (q : Components G S) (c : C)
    (hq : owner S d cv (.inr q) = c) :
    ∃ u v, u ≠ v ∧ c ∈ palette (localOwner S a d cv u) ∧ c ∈ palette (localOwner S a d cv v) := by
  have hS : 2 ≤ S.card := by
    have H : S.card = 3 := by simpa using (Fintype.card_congr a).symm
    omega
  obtain ⟨e,f,x,y,u,v,huv,_,hx,hy,hu,hv,hxe,hue,hyf,hvf⟩ :=
    comp_boundary_two_distinct G S conn hS q
  let U := a.symm ⟨u,hu⟩
  let W := a.symm ⟨v,hv⟩
  have hU : (a U).val = u := congrArg Subtype.val (a.apply_symm_apply _)
  have hW : (a W).val = v := congrArg Subtype.val (a.apply_symm_apply _)
  have reach (w : Fin 3) (z : V) (g : E) (hw : (a w).val ∈ G.ends g)
      (hz : z ∈ componentVerts G S q) (hzg : z ∈ G.ends g) :
      c ∈ palette (localOwner S a d cv w) := by
    obtain ⟨out,hout⟩ := (mem_componentVerts G S q z).mp hz
    obtain ⟨p,hp⟩ := port_onto L (a w).val g ((mem_ports G _ _).mpr hw)
    apply active_subset _ p
    rw [outside_active L S a d hc cv w p ⟨z,out⟩ (hp.symm ▸ hzg) c,hout]
    exact hq
  exact ⟨U,W,fun h => huv (hU.symm.trans ((congrArg (fun z => (a z).val) h).trans hW)),
    reach U x e (hU.symm ▸ hue) hx hxe,reach W y f (hW.symm ▸ hvf) hy hyf⟩

include hc ht in
theorem every_colour_twice (conn : DeleteConnected G) (c : C) :
    ∃ u v, u ≠ v ∧ c ∈ palette (localOwner S a d cv u) ∧ c ∈ palette (localOwner S a d cv v) := by
  have hm := (literalCircuit_iff_minimal ..).mp (hc c)
  obtain ⟨x,hx⟩ := hm.2.1
  by_cases inS : x ∈ S
  · let u := a.symm ⟨x,inS⟩
    have hu : (a u).val = x := congrArg Subtype.val (a.apply_symm_apply _)
    have hdnz : (d c).1 (a u) ≠ zeroMask := by
      rwa [← hu,reconstruct,dif_pos (a u).property] at hx
    have H : ∃ j, selected ((d c).1 (a u)) j = true := by
      generalize (d c).1 (a u) = m at hdnz
      rcases m with ⟨p,q,r,s⟩
      cases p <;> cases q <;> cases r <;> cases s <;> first | contradiction | decide
    obtain ⟨j,hj⟩ := H
    have hp : c ∈ palette (localOwner S a d cv u) :=
      mem_image.mpr ⟨j,mem_univ _,(owner_spec S d cv (.inl (a u,j)) c).mp hj⟩
    obtain ⟨i,hi⟩ := active_somewhere L S a d hc ht cv u c hp
    obtain ⟨y,hy,hneq⟩ := second_end (port_ends L (a u).val i)
    by_cases yin : y ∈ S
    · let v := a.symm ⟨y,yin⟩
      have hv : (a v).val = y := congrArg Subtype.val (a.apply_symm_apply _)
      obtain ⟨j,hj⟩ := port_onto L (a v).val _ ((mem_ports G _ _).mpr (hv.symm ▸ hy))
      refine ⟨u,v,fun h => hneq (hv.symm.trans (congrArg (fun z => (a z).val) h.symm)),hp,?_⟩
      apply active_subset _ j
      rw [← internal_transfer L S a d hc cv u v i j hj.symm]
      exact hi
    · exact outer_twice L S a d hc cv conn _ c ((outside_active L S a d hc cv u i ⟨y,yin⟩ hy c).mp hi)
  · rw [reconstruct,dif_neg inS] at hx
    have H : (d c).2 (Quot.mk _ ⟨x,inS⟩) = true := by
      cases B : (d c).2 (Quot.mk _ ⟨x,inS⟩)
      · exact False.elim (hx (by rw [B]; rfl))
      · rfl
    exact outer_twice L S a d hc cv conn _ c ((owner_spec S d cv (.inr _) c).mp H)

include hc ht in
theorem compressed_colour_bound (conn : DeleteConnected G) : Fintype.card C ≤ 3 := by
  apply three_palette_bound (fun v => palette (localOwner S a d cv v))
  · exact every_colour_twice L S a d hc ht cv conn
  · intro v
    obtain ⟨i,x,he,hx⟩ := exterior_port L S a v
    apply palette_le_three _ i
    rw [exterior_singleton L S a d hc cv v i ⟨x,hx⟩ he,card_singleton]
  · intro v hv
    obtain ⟨i,hi⟩ := triple_port _ hv
    obtain ⟨x,hx,hneq⟩ := second_end (port_ends L (a v).val i)
    have xin : x ∈ S := by
      by_contra hn
      have HS := exterior_singleton L S a d hc cv v i ⟨x,hn⟩ hx
      rw [hi] at HS
      have HD := congrArg Finset.card HS
      simp [hv] at HD
    let u := a.symm ⟨x,xin⟩
    have hu : (a u).val = x := congrArg Subtype.val (a.apply_symm_apply _)
    obtain ⟨j,hj⟩ := port_onto L (a u).val _ ((mem_ports G _ _).mpr (hu.symm ▸ hx))
    refine ⟨u,fun h => hneq (hu.symm.trans (congrArg (fun z => (a z).val) h.symm)),?_⟩
    have sub := active_subset (localOwner S a d cv u) j
    rw [← internal_transfer L S a d hc cv v u i j hj.symm,hi] at sub
    apply (eq_of_subset_of_card_le sub ?_).symm
    obtain ⟨z,y,he,hy⟩ := exterior_port L S a u
    rw [hv]
    apply palette_le_three _ z
    rw [exterior_singleton L S a d hc cv u z ⟨y,hy⟩ he,card_singleton]

omit cv in
include hc ht in
theorem physical_colour_bound (conn : DeleteConnected G)
    (hp : ∀ p : PhysicalOcc S, ∃! c, p.val ∈ toPointSet (reconstruct S (d c))) :
    Fintype.card C ≤ 3 :=
  compressed_colour_bound L S a d hc ht ((partition_iff S d).mp hp) conn

#print axioms exterior_port
#print axioms active_somewhere
#print axioms every_colour_twice
#print axioms compressed_colour_bound
#print axioms physical_colour_bound
end TIR2.AM13.Colour
