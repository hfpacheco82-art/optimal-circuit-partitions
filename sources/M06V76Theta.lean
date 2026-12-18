import M06V76Triple
import M06V75LocalRowsEquilibrium

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M06.V75 M06.V77
namespace M06V76

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem triple_tag_of_card :
    ∀ t : CycleTag 5, (Finset.univ.filter (onCycle t)).card = 3 →
      ∃ i, t = .triple i := by decide

/-- Under the actual normalized equations, one positive triple at a labelled
pentagon yields five triples, hence an impossible Petersen obstruction. -/
theorem equilibrium_pentagon_no_triple (G : Network V E)
    (conn : cutConnected G Finset.univ Finset.univ)
    (hn : 12 ≤ Fintype.card V)
    {r : V → ℝ} (D : CycleEquilibrium G r)
    (hr : ∀ v, 0<r v) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (Q : Finset V) (q : Fin 5 ↪ V) (edge : Fin 5 → E)
    (ends : ∀ i, G.ends (edge i) = {q i,q (i+1)})
    (qset : Q = Finset.univ.image q)
    (qSat : saturated G r Q) (qCycle : M06.V74.Cycle G Q)
    (T : Finset V) (hT : T ∈ D.supports) (pT : 0 < D.mass T)
    (htriple : (Q ∩ T).card = 3) : False := by
  classical
  have qmem (i : Fin 5) : q i ∈ Q := by rw [qset]; simp
  have classify := equilibrium_labelled_classification G D hr budget (Or.inr rfl : 4=3 ∨ 4=4)
    q edge ends Q qSat qCycle qset
  obtain ⟨tag,hwhole,hrow⟩ :=
    exists_labelled_catalogue D.supports D.mass q (Or.inr rfl : 4=3 ∨ 4=4) Q qmem classify
  have prev : ∀ i : Fin 5, i-1+1=i := by decide
  obtain ⟨hs,hf⟩ := local_rows G D.supports D.mass D.nonnegative tag q edge ends prev finish5 start5 hrow D.unit
  have hu := pair_triple_uniform _ _ hs hf
  have himg : (Finset.univ.filter (onCycle (tag T))).image q = Q ∩ T := by
    ext v
    rw [qset]
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,(hrow T hT pT i).mpr hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,(hrow T hT pT i).mp hi,rfl⟩
  have hc : (Finset.univ.filter (onCycle (tag T))).card = 3 := by
    rw [← Finset.card_image_of_injective _ q.injective,himg,htriple]
  obtain ⟨j,hj⟩ := triple_tag_of_card (tag T) hc
  have hpos : 0 < massAt D.supports D.mass tag (.triple j) := by
    have H := Finset.single_le_sum (s:=D.supports.filter (fun S => tag S = .triple j)) (f:=D.mass)
      (fun S hm => D.nonnegative S (Finset.mem_filter.mp hm).1)
      (Finset.mem_filter.mpr ⟨hT,hj⟩)
    exact lt_of_lt_of_le pT H
  have all_exists (i : Fin 5) :
      ∃ S∈D.supports, 0<D.mass S ∧ tag S = .triple i := by
    apply positive_mass_has_support
    have hi := (hu i).2
    have hj := (hu j).2
    linarith
  choose S Ssupp Spos using all_exists
  have trips (i j : Fin 5) : q j ∈ S i ↔ tripleIndex i j := by
    rw [hrow (S i) (Ssupp i) (Spos i).1 j,(Spos i).2]
    rfl
  have noCross (i : Fin 5) : M06.V73.cross G Q (S i) = ∅ := by
    have I : (Q∩S i).Nonempty :=
      ⟨q i,Finset.mem_inter.mpr ⟨qmem i,(trips i i).mpr (Or.inl rfl)⟩⟩
    have hn' : Q ≠ S i := by
      intro h
      have hm := (trips i (i-1)).mp (h ▸ qmem (i-1))
      have ht : ∀ i : Fin 5, ¬tripleIndex i (i-1) := by decide
      exact ht i hm
    exact (positive_cycle_pair G r hr budget Q (S i) qSat (D.sat (S i) (Ssupp i))
      qCycle (D.cycleDegree (S i) (Ssupp i) (Spos i).1) hn' I).2
  obtain ⟨i,hi⟩ := network_triples_force_branch G conn hn Q q qset
    (fun i => ⟨q.injective.ne (by
      have hh : ∀ i : Fin 5, i ≠ i+1 := by decide
      exact hh i),edge i,ends i⟩)
    qCycle S trips (fun i => (D.sat (S i) (Ssupp i)).1)
    (fun i _ => by rcases D.short (S i) (Ssupp i) (Spos i).1 with h|h <;> omega)
    (fun i u v hu hU hv hV hadj => by
      obtain ⟨_,e,he⟩ := hadj
      have hmem : e ∈ M06.V73.cross G Q (S i) := by
        unfold M06.V73.cross
        refine Finset.mem_sdiff.mpr ⟨(mem_inside_iff_endpoints G).mpr ?_,?_⟩
        · rw [he]
          simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hu,hv]
        · intro heU
          rcases Finset.mem_union.mp heU with hQ|hS
          · exact hV ((mem_inside_iff_endpoints G).mp hQ (by simp [he]))
          · exact hU ((mem_inside_iff_endpoints G).mp hS (by simp [he]))
      rw [noCross i] at hmem
      exact Finset.not_mem_empty _ hmem)
  exact hi (D.cycleDegree (S i) (Ssupp i) (Spos i).1)

#print axioms triple_tag_of_card
#print axioms equilibrium_pentagon_no_triple
end M06V76
