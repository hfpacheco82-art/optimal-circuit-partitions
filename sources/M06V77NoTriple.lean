import M06V77Normalization
import M06V77CyclePairs
import M06V76Cover
import M06V74Unit

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
namespace M06.V77

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E) {r : V → ℝ} (C : CycleEquilibrium G r)

theorem normalized_cycle_eq_of_noncanonical (D : OptimalData G r)
    (hr : ∀ v,0<r v) (cap : ∀ v,r v≤1/6) (total : ∑ v,r v=1)
    (budget : ∀ U,eligible G U → 6≤cost G r U)
    (consistent : ∀ v i w j, D.sels v i = D.sels w j →
       (D.localFace v).T i = (D.localFace w).T j)
    (bad : ¬ Canonical G D) : Nonempty (CycleEquilibrium G r) :=
  normalize_noncanonical G D hr cap total budget
    (M06.V74.unit_selectors_of_positive_budget G D hr cap total budget
      (card_at_least_six r cap total) consistent) bad

theorem each_positive_weight_le_one (S : Finset V) (hs : S∈C.supports) (hp : 0<C.mass S) :
    C.mass S≤1 := by
  obtain ⟨v,hv⟩ := (C.sat S hs).1.1
  have hd := C.cycleDegree S hs hp v hv
  have hc := exits_count G S v
  obtain ⟨e,he⟩ := Finset.card_pos.mp
    (show 0<((ports G v).filter (fun e => e∉inside G S)).card by omega)
  obtain ⟨heP,heS⟩ := Finset.mem_filter.mp he
  have h := Finset.single_le_sum
    (f:=fun T => if v∈T ∧ e∉inside G T then C.mass T else 0)
    (fun T hT => by
      by_cases hh : v∈T ∧ e∉inside G T <;> simp [hh,C.nonnegative T hT]) hs
  have hQ : C.mass S ≤ outgoing G C.supports C.mass v e := by
    simpa [hv,heS,outgoing] using h
  rwa [C.unit v e heP] at hQ

noncomputable def edgeMass (e : E) : ℝ :=
  ∑ S ∈ C.supports, if e∈inside G S then C.mass S else 0

theorem edgeMass_two (e : E) : edgeMass G C e=2 := by
  have hE : (G.ends e).Nonempty := Finset.card_pos.mp (by rw [G.loopless]; decide)
  obtain ⟨v,hv⟩ := hE
  have hP := C.unit v e ((mem_ports G v e).mpr hv)
  have heq : cover C.supports C.mass v = outgoing G C.supports C.mass v e + edgeMass G C e := by
    unfold cover outgoing edgeMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hs
    by_cases h : e∈inside G S
    · have hp := (mem_inside_iff_endpoints G).mp h hv
      simp [h,hp]
    · by_cases hp : v∈S <;> simp [h,hp]
  linarith [C.coverage v]

theorem another_positive_on_each_edge (S : Finset V) (hs : S∈C.supports) (hp : 0<C.mass S)
    (e : E) (he : e∈inside G S) :
    ∃ T∈C.supports, 0<C.mass T ∧ T≠S ∧ e∈inside G T := by
  by_contra hn
  have hh : edgeMass G C e = C.mass S := by
    unfold edgeMass
    rw [Finset.sum_eq_single_of_mem S hs]
    · simp [he]
    · intro T hT hnS
      by_cases heT : e∈inside G T
      · have hx : ¬ 0<C.mass T := fun ht => hn ⟨T,hT,ht,hnS,heT⟩
        simp [heT,le_antisymm (le_of_not_gt hx) (C.nonnegative T hT)]
      · simp [heT]
  linarith [edgeMass_two G C e, each_positive_weight_le_one G C S hs hp]

noncomputable def positiveSupports : Finset (Finset V) := by
  classical
  exact C.supports.filter fun S => 0<C.mass S

theorem mem_positiveSupports (S : Finset V) :
    S∈positiveSupports G C ↔ S∈C.supports ∧ 0<C.mass S := by
  classical
  exact Finset.mem_filter

theorem positiveSupports_nonempty
    (cap : ∀ v,r v≤1/6) (total : ∑ v,r v=1) : (positiveSupports G C).Nonempty := by
  have n := card_at_least_six r cap total
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card V)
  by_contra h
  have H := C.coverage v
  unfold cover at H
  have zero : (∑ S∈C.supports, if v∈S then C.mass S else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S hs
    have H' : ¬ 0<C.mass S := fun hP => h ⟨S,(mem_positiveSupports G C S).2 ⟨hs,hP⟩⟩
    simp [le_antisymm (le_of_not_gt H') (C.nonnegative S hs)]
  linarith

/-- If all positive supports are pentagons, there must be a triple overlap.
This is the actual graph/rank leg: the two-face incidence is proved from the
weights and the simple graph, rather than supplied as a table. -/
theorem pentagon_equilibrium_forces_triple
    (conn : cutConnected G Finset.univ Finset.univ)
    (hr : ∀ v,0<r v) (cap : ∀ v,r v≤1/6) (total : ∑ v,r v=1)
    (budget : ∀ U,eligible G U → 6≤cost G r U)
    (allfive : ∀ S∈positiveSupports G C,S.card=5) :
    ∃ S∈positiveSupports G C, ∃ T∈positiveSupports G C,S≠T ∧ (S∩T).card=3 := by
  by_contra hn
  let F' := positiveSupports G C
  have hm (S : Finset V) (hS : S∈F') := (mem_positiveSupports G C S).mp hS
  have hs (S : Finset V) (hS : S∈F') := C.sat S (hm S hS).1
  have hcy (S : Finset V) (hS : S∈F') := C.cycleDegree S (hm S hS).1 (hm S hS).2
  apply M06V76.network_pentagon_crossings_impossible G conn r total F'
    (positiveSupports_nonempty G C cap total)
    (fun S hS => ⟨(hs S hS).2.1,(hs S hS).1,(hs S hS).2.2⟩)
    hcy allfive
  · intro S hS T hT ne e heS heT
    have hsub : G.ends e ⊆ S∩T :=
      Finset.subset_inter ((mem_inside_iff_endpoints G).mp heS) ((mem_inside_iff_endpoints G).mp heT)
    have h2 := Finset.card_le_card hsub
    rw [G.loopless] at h2
    have hp : (S∩T).Nonempty := Finset.card_pos.mp (by omega)
    have HH := (positive_cycle_pair G r hr budget S T (hs S hS) (hs T hT) (hcy S hS) (hcy T hT) ne hp).1
    have hc : (S∩T).card=2 := by
      rcases HH with hh|hh
      · exact hh.1
      · exact False.elim (hn ⟨S,hS,T,hT,ne,hh.1⟩)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc,G.loopless])).symm
  · intro S hS e he
    obtain ⟨T,hT,hp,hn,heT⟩ := another_positive_on_each_edge G C S (hm S hS).1 (hm S hS).2 e he
    exact ⟨T,(mem_positiveSupports G C T).2 ⟨hT,hp⟩,hn,heT⟩

end M06.V77
