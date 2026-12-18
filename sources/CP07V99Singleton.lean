import CP07V99Boundary

open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

theorem exterior_singleton_connected (h : DeleteConnected G) (a : V)
    (q r : Components G ({a} : Finset V)) : q = r := by
  obtain ⟨y,rfl⟩ := Quot.mk_surjective r
  by_contra hn
  let Q := componentVerts G ({a} : Finset V) q
  have ha : a ∉ Q := fun H => ((mem_componentVerts G _ q a).1 H).choose (Finset.mem_singleton_self _)
  have hy : y.val ∉ Q := fun H => hn ((mem_componentVerts G _ q y.val).1 H).choose_spec.symm
  have hya : y.val ≠ a := by simpa using y.property
  obtain ⟨e,x,z,hx,hz,hza,hxe,hze⟩ :=
    h a Q ha (componentVerts_nonempty G _ q) ⟨y.val,hya,hy⟩
  exact hza (Finset.mem_singleton.mp (neighbour_in_selected G _ q e hx hz hxe hze))

theorem every_edge_has_exterior (a : V) (e : E) :
    ∃ x ∈ G.ends e, x ∉ ({a} : Finset V) := by
  obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp (G.loopless e)
  by_cases hu : u = a
  · exact ⟨v,by simp [he],by simpa [hu] using huv.symm⟩
  · exact ⟨u,by simp [he],by simpa using hu⟩

theorem single_changed_circuit (h : DeleteConnected G) (a : V) {m : V → Mask}
    (hm : minimal L m) (hs : OnlyStars ({a} : Finset V) m) :
    m = singleTrio a ∨ m = (fun _ => TIR2.Amigo05.V70.starMask) := by
  let S : Finset V := {a}
  let r : OriginalRelations L S := ⟨m,hm.1,hs⟩
  obtain ⟨w,_,hwo⟩ := every_edge_has_exterior (G := G) a (L.port a 0)
  let c : Components G S := Quot.mk _ ⟨w,hwo⟩
  let b := (compress L S r).2 c
  have ho (v : V) (hv : v ∉ S) : m v = starMask b := by
    have H := congrFun (reconstruct_compress L S r) v
    rw [reconstruct,dif_neg hv] at H
    exact H.symm.trans (congrArg (fun q => starMask ((compress L S r).2 q))
      (exterior_singleton_connected h a _ c))
  have hf (p : Fin 3) : flagAt (m a) p = b := by
    let e := L.port a p
    have ha : a ∈ G.ends e := by
      apply (mem_ports G a _).mp
      rw [← L.onboard a]
      exact Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩
    obtain ⟨v,hv,hvo⟩ := every_edge_has_exterior (G := G) a e
    obtain ⟨q,hq⟩ := port_onto L v e ((mem_ports G v e).mpr hv)
    have H : e ∈ localActive L m v ↔ b = true := by
      rw [← hq,mem_localActive_flag,ho v hvo,flagAt_starMask]
    exact Bool.eq_iff_iff.mpr ((mem_localActive_flag L m a p).symm.trans ((hm.1 e a ha v hv).trans H))
  have hma : m a = localCoordinates.symm ((fun _ => b),(m a).2.2.1) :=
    localCoordinates.injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext (funext hf) rfl)
  by_cases ht : (m a).2.2.1 = true
  · left
    symm
    apply hm.2.2 (singleTrio a)
    · intro v
      by_cases hv : v = a
      · subst v
        rw [hma,ht]
        unfold singleTrio
        simp only [if_pos rfl]
        have HH : ∀ b : Bool, subMask cornerTrio (localCoordinates.symm (fun _ => b,true)) := by
          intro b; cases b <;> unfold subMask <;> decide
        exact HH b
      · simp [singleTrio,hv,subMask,zeroMask]
    · exact (singleTrio_minimal L a).1
    · exact (singleTrio_minimal L a).2.1
  · have Ht : (m a).2.2.1 = false := Bool.eq_false_iff.mpr ht
    have H : ∀ v, m v = starMask b := by
      intro v
      by_cases hv : v = a
      · subst v
        rw [hma,Ht]
        exact (by decide : ∀ b : Bool, localCoordinates.symm (fun _ => b,false) = starMask b) b
      · apply ho
        simpa [S] using hv
    right
    have hb : b = true := by
      by_cases hn : b = true
      · exact hn
      · exfalso
        obtain ⟨v,hv⟩ := hm.2.1
        exact hv (H v |>.trans (by rw [Bool.eq_false_iff.mpr hn]; rfl))
    exact funext (fun v => (H v).trans (by rw [hb]; rfl))

end TIR2.CP07.V99
