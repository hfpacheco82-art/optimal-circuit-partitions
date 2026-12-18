import M05V70Topology
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

structure Labelling (G : Network V E) where
  port : V → Fin 3 ↪ E
  onboard : ∀ v, Finset.univ.map (port v) = ports G v

variable {G : Network V E} (L : Labelling G)

def flagAt (m : Mask) (i : Fin 3) : Bool :=
  if i = 0 then (flags m).1 else if i = 1 then (flags m).2.1 else (flags m).2.2

def localActive (m : V → Mask) (v : V) : Finset E :=
  (Finset.univ.filter fun i => flagAt (m v) i).map (L.port v)

def coherent (m : V → Mask) : Prop :=
  ∀ e : E, ∀ u ∈ G.ends e, ∀ v ∈ G.ends e,
    e ∈ localActive L m u ↔ e ∈ localActive L m v

def activeEdges (m : V → Mask) : Finset E :=
  Finset.univ.biUnion (localActive L m)

def activeVertices (m : V → Mask) : Finset V :=
  Finset.univ.filter (fun v => t (m v) > 0)

def subMask (m n : Mask) : Prop :=
  (m.1 = true → n.1 = true) ∧ (m.2.1 = true → n.2.1 = true) ∧
  (m.2.2.1 = true → n.2.2.1 = true) ∧ (m.2.2.2 = true → n.2.2.2 = true)

def restricted (m : V → Mask) (U : Finset V) : V → Mask :=
  fun v => if v ∈ U then m v else zeroMask

/-- Literal pointwise subcolumn minimality of a nonempty binary relation. -/
def minimal (m : V → Mask) : Prop :=
  coherent L m ∧ (∃ v, m v ≠ zeroMask) ∧
  ∀ n : V → Mask, (∀ v, subMask (n v) (m v)) → coherent L n →
    (∃ v, n v ≠ zeroMask) → n = m

theorem label_exists (G : Network V E) : Nonempty (Labelling G) := by
  classical
  have HC (v : V) : Fintype.card ↥(ports G v) = 3 := by
    rw [Fintype.card_coe]
    exact G.cubic v
  let ep (v : V) : Fin 3 ≃ ↥(ports G v) :=
    (Fintype.equivFinOfCardEq (HC v)).symm
  let port (v : V) : Fin 3 ↪ E := (ep v).toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨port,fun v => ?_⟩⟩
  ext e
  constructor
  · intro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hm
    rw [← hj]
    exact (ep v j).property
  · intro he
    exact Finset.mem_map.mpr ⟨(ep v).symm ⟨e,he⟩,Finset.mem_univ _,by simp [port]⟩

theorem local_active_card (m : V → Mask) (v : V) : (localActive L m v).card = t (m v) := by
  rw [localActive,Finset.card_map,Finset.card_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ,Fin.sum_univ_succ]
  obtain ⟨a,b,c,u⟩ := m v
  cases a <;> cases b <;> cases c <;> cases u <;> decide

theorem local_active_end (m : V → Mask) (v : V) {e : E}
    (h : e ∈ localActive L m v) : v ∈ G.ends e := by
  have he : e ∈ ports G v := by
    rw [← L.onboard v]
    obtain ⟨i,hi,hie⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hie⟩
  exact (mem_ports G v e).mp he

theorem active_inter_eq (m : V → Mask) (hc : coherent L m) (v : V) :
    activeEdges L m ∩ ports G v = localActive L m v := by
  ext e
  constructor
  · intro he
    obtain ⟨ha,hv⟩ := Finset.mem_inter.mp he
    obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp ha
    exact (hc e u (local_active_end L m u hu) v ((mem_ports G v e).mp hv)).mp hu
  · intro he
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,he⟩,
      (mem_ports G v e).mpr (local_active_end L m v he)⟩

theorem active_degree (m : V → Mask) (hc : coherent L m) (v : V) :
    subdegree G (activeEdges L m) v = t (m v) := by
  unfold subdegree
  rw [active_inter_eq L m hc v,local_active_card]

theorem active_inside (m : V → Mask) (hc : coherent L m) :
    activeEdges L m ⊆ inside G (activeVertices m) := by
  intro e he
  apply (mem_inside_iff_endpoints G).mpr
  intro v hv
  have h : e ∈ activeEdges L m ∩ ports G v :=
    Finset.mem_inter.mpr ⟨he,(mem_ports G v e).mpr hv⟩
  rw [active_inter_eq L m hc v] at h
  have h₀ := Finset.card_pos.mpr (show (localActive L m v).Nonempty from ⟨e,h⟩)
  rw [local_active_card] at h₀
  simpa [activeVertices] using h₀

theorem local_active_zero (v : V) : localActive L (fun _ => zeroMask) v = ∅ := by
  unfold localActive
  rw [Finset.filter_false_of_mem]
  · simp
  · intro i hi
    change flagAt zeroMask i ≠ true
    fin_cases i <;> decide

theorem restriction_coherent (m : V → Mask) (hc : coherent L m) (U : Finset V)
    (hcut : ∀ e ∈ activeEdges L m, (U ∩ G.ends e).card ≠ 1) :
    coherent L (restricted m U) := by
  intro e u hu v hv
  classical
  have off (x : V) (hx : x ∉ U) : e ∉ localActive L (restricted m U) x := by
    unfold restricted
    have H : localActive L (fun y => if y∈U then m y else zeroMask) x =
        localActive L (fun _ => zeroMask) x := by simp [localActive,hx]
    rw [H,local_active_zero]
    simp
  have on (x : V) (hx : x ∈ U) :
      localActive L (restricted m U) x = localActive L m x := by
    simp [localActive,restricted,hx]
  have no (x y : V) (hx : x∈U) (hxe : x∈G.ends e)
      (hy : y∉U) (hye : y∈G.ends e) : e ∉ localActive L m x := by
    intro he
    have hyx : y ≠ x := fun hh => hy (hh.symm ▸ hx)
    have hends : ({x,y} : Finset V) = G.ends e := by
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff,hxe,hye]
      · simp [G.loopless,Finset.card_pair hyx.symm]
    have H : U ∩ G.ends e = {x} := by
      rw [← hends]
      ext a
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨_,rfl|rfl⟩
        · rfl
        · contradiction
      · intro h
        subst a
        simp [hx]
    exact hcut e (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,he⟩) (by simp [H])
  by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
  · rw [on u huU,on v hvU]; exact hc e u hu v hv
  · rw [on u huU]; exact iff_of_false (no u v huU hu hvU hv) (off v hvU)
  · rw [on v hvU]; exact iff_of_false (off u huU) (no v u hvU hv huU hu)
  · exact iff_of_false (off u huU) (off v hvU)

theorem submask_restrict (m : V → Mask) (U : Finset V) (v : V) :
    subMask (restricted m U v) (m v) := by
  by_cases h : v ∈ U <;> simp [restricted,subMask,zeroMask,h]

theorem t_positive_nonzero (m : Mask) (h : 0 < t m) : m ≠ zeroMask := by
  intro H
  subst m
  have := show t zeroMask = 0 by decide
  omega

theorem active_connected_of_minimal (m : V → Mask) (hm : minimal L m) :
    cutConnected G (activeVertices m) (activeEdges L m) := by
  intro U hU hne hp
  by_contra hn
  push_neg at hn
  obtain ⟨u,hu⟩ := hne
  obtain ⟨v,hv,hvU⟩ := Finset.not_subset.mp (fun h => hp (Finset.Subset.antisymm hU h))
  have ht (x : V) (hx : x ∈ activeVertices m) : t (m x) > 0 := by
    simpa [activeVertices] using hx
  have H := hm.2.2 (restricted m U) (submask_restrict m U) (restriction_coherent L m hm.1 U hn)
    ⟨u,by simpa [restricted,hu] using t_positive_nonzero (m u) (ht u (hU hu))⟩
  have N := congrFun H v
  simp [restricted,hvU] at N
  exact t_positive_nonzero (m v) (ht v hv) N.symm

end TIR2.Amigo05.V70
