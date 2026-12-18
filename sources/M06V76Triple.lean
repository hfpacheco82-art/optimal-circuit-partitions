import M06V76NetworkAdj

open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06V76

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def tripleIndex (i j : Fin 5) : Prop := j=i ∨ j=i+1 ∨ j=i+2
instance : DecidableRel tripleIndex := fun _ _ => by unfold tripleIndex; infer_instance

/-- Genuine graph bridge from five saturated triple intersections to Petersen:
the exterior spokes and their distinctness are deduced from graph degree
and the no-exclusive-edge property. -/
theorem network_triples_force_branch (G : Network V E)
    (conn : cutConnected G Finset.univ Finset.univ)
    (hn : 12 ≤ Fintype.card V)
    (Q : Finset V) (q : Fin 5 ↪ V)
    (qset : Q = Finset.univ.image q)
    (rim : ∀ i, adjacent G (q i) (q (i+1)))
    (qcycle : M06.V74.Cycle G Q)
    (S : Fin 5 → Finset V)
    (htriple : ∀ i j, q j ∈ S i ↔ tripleIndex i j)
    (eligibleS : ∀ i, eligible G (S i))
    (short : ∀ i, M06.V74.Cycle G (S i) → (S i).card ≤ 5)
    (exclusive : ∀ i u v, u ∈ Q → u ∉ S i → v ∈ S i → v ∉ Q → ¬adjacent G u v) :
    ∃ i, ¬M06.V74.Cycle G (S i) := by
  classical
  have qmem (i : Fin 5) : q i ∈ Q := by
    rw [qset]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have outer (i : Fin 5) : ∃ x, adjacent G (q i) x ∧ x ∉ Q := by
    by_contra! h
    have le : neighbors (adjacent G) (q i) ⊆ Q.filter (adjacent G (q i)) := by
      intro v hv
      have ha := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨h v ha,ha⟩
    have hc := Finset.card_le_card le
    rw [adjacent_cubic, ← subdegree_neighbors G Q (qmem i), qcycle (q i) (qmem i)] at hc
    omega
  choose x hx using outer
  have prev : ∀ i : Fin 5, i-1+1=i := by decide
  have diff : ∀ i : Fin 5, i-1≠i+1 := by decide
  have prevAdj (i : Fin 5) : adjacent G (q i) (q (i-1)) :=
    adjacent_symm G (by simpa only [prev] using rim (i-1))
  have neigh (i : Fin 5) : neighbors (adjacent G) (q i) = {q (i-1),q (i+1),x i} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [neighbors,Finset.insert_subset_iff,Finset.singleton_subset_iff,prevAdj,rim,(hx i).1]
    · have h₀ : q (i-1) ≠ q (i+1) := fun h => diff i (q.injective h)
      have hd (j : Fin 5) : q j ≠ x i := fun h => (hx i).2 (h ▸ qmem j)
      simp [adjacent_cubic, h₀, hd]
  have twoAt (i : Fin 5) (v : V) (hv : v ∈ S i) :
      ∃ u w, u ∈ S i ∧ w ∈ S i ∧ u ≠ w ∧ adjacent G v u ∧ adjacent G v w := by
    have hc := (eligibleS i).2.2 v hv
    rw [subdegree_neighbors G (S i) hv] at hc
    obtain ⟨u,w,hu,hw,hn⟩ := Finset.one_lt_card_iff.mp hc
    exact ⟨u,w,(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hw).1,hn,
      (Finset.mem_filter.mp hu).2,(Finset.mem_filter.mp hw).2⟩
  have needed (i j k : Fin 5) (hj : q j ∈ S i)
      (hk : k = j-1 ∨ k = j+1) (hk' : q k ∉ S i) : x j ∈ S i := by
    by_contra hn
    obtain ⟨u,w,hu,hw,hnw,huA,hwA⟩ := twoAt i (q j) hj
    have restricted (v : V) (hv : v ∈ S i) (ha : adjacent G (q j) v) :
        v=q (j-1) ∨ v=q (j+1) := by
      have hm : v ∈ neighbors (adjacent G) (q j) := by simp [neighbors,ha]
      rw [neigh] at hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with he | he | he
      · exact Or.inl he
      · exact Or.inr he
      · exact (hn (he ▸ hv)).elim
    rcases restricted u hu huA with h₁ | h₁ <;>
      rcases restricted w hw hwA with h₂ | h₂
    · exact hnw (h₁.trans h₂.symm)
    · rcases hk with rfl|rfl
      · exact hk' (h₁ ▸ hu)
      · exact hk' (h₂ ▸ hw)
    · rcases hk with rfl|rfl
      · exact hk' (h₂ ▸ hw)
      · exact hk' (h₁ ▸ hu)
    · exact hnw (h₁.trans h₂.symm)
  have missPrev : ∀ i : Fin 5, ¬tripleIndex i (i-1) := by decide
  have missNext : ∀ i : Fin 5, ¬tripleIndex i ((i+2)+1) := by decide
  have hstart (i : Fin 5) : x i ∈ S i :=
    needed i i (i-1) ((htriple i i).mpr (Or.inl rfl)) (Or.inl rfl)
      (fun h => missPrev i ((htriple _ _).mp h))
  have hend (i : Fin 5) : x (i+2) ∈ S i :=
    needed i (i+2) ((i+2)+1) ((htriple i (i+2)).mpr (Or.inr (Or.inr rfl))) (Or.inr rfl)
      (fun h => missNext i ((htriple _ _).mp h))
  have partition : ∀ i j : Fin 5, i ≠ j → ¬tripleIndex i j ∨ ¬tripleIndex (i-2) j := by decide
  have subadd : ∀ i : Fin 5, i-2+2=i := by decide
  have xInj : Function.Injective x := by
    intro i j h
    by_contra hn'
    rcases partition i j hn' with h₀ | h₀
    · exact exclusive i (q j) (x i) (qmem j) (fun h => h₀ ((htriple i j).mp h))
        (hstart i) (hx i).2 (h.symm ▸ (hx j).1)
    · have hs : x i ∈ S (i-2) := by simpa only [subadd] using hend (i-2)
      exact exclusive (i-2) (q j) (x i) (qmem j) (fun h => h₀ ((htriple (i-2) j).mp h))
        hs (hx i).2 (h.symm ▸ (hx j).1)
  let w : PetVertex ↪ V :=
    ⟨fun p => if p.2 then x p.1 else q p.1, by
      intro p t h
      obtain ⟨i,b⟩ := p; obtain ⟨j,c⟩ := t
      cases b <;> cases c <;> simp at h ⊢
      · exact h
      · exact ((hx j).2 (h ▸ qmem i)).elim
      · exact ((hx i).2 (h.symm ▸ qmem j)).elim
      · exact xInj h⟩
  have hq (i : Fin 5) (j : Fin 5) (hji : j ≠ i) : ¬adjacent G (x i) (q j) := by
    intro ha
    rcases partition i j hji.symm with h₀ | h₀
    · exact exclusive i (q j) (x i) (qmem j) (fun h => h₀ ((htriple i j).mp h))
        (hstart i) (hx i).2 (adjacent_symm G ha)
    · have hs : x i ∈ S (i-2) := by simpa only [subadd] using hend (i-2)
      exact exclusive (i-2) (q j) (x i) (qmem j) (fun h => h₀ ((htriple (i-2) j).mp h))
        hs (hx i).2 (adjacent_symm G ha)
  have h10 : ∀ i : Fin 5, i+1≠i := by decide
  have h20 : ∀ i : Fin 5, i+2≠i := by decide
  apply some_crossing_branches (adjacent G) (adjacent_symm G) (adjacent_reachable G conn)
    (adjacent_cubic G) hn w rim (fun i => (hx i).1) S (fun T => ¬M06.V74.Cycle G T)
  · intro i h; exact short i (Classical.byContradiction h)
  · intro i
    exact ⟨(htriple _ _).mpr (Or.inl rfl),(htriple _ _).mpr (Or.inr (Or.inl rfl)),
      (htriple _ _).mpr (Or.inr (Or.inr rfl)),hstart i,hend i⟩
  · intro i
    exact ⟨hq i _ (h10 i),hq i _ (h20 i),fun h => h.1 rfl⟩
  · intro i
    exact twoAt i (x i) (hstart i)

#print axioms network_triples_force_branch
end M06V76
