import V57Boundary

open scoped BigOperators

namespace TIR2.V57.Geometry

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)
variable (S : Finset V) (K : Finset (V × Finset E))

/-- Literal number of selections at a given block and port.
Selections are individual real occurrences: `S` stores stars and `K`
stores pairs of a vertex and its selected two-port corner. -/
def localHits (v : V) (e : E) : ℕ :=
  (∑ k ∈ K, if k.1=v ∧ e ∈ k.2 then 1 else 0) +
    if v ∈ S ∧ v ∈ G.ends e then 1 else 0

def allHits (e : E) : ℕ :=
  (∑ k ∈ K, if e ∈ k.2 then 1 else 0) + ∑ v ∈ S, if v ∈ G.ends e then 1 else 0

def flags : Finset E := Finset.univ.filter fun e => ∃ v ∈ G.ends e, Odd (localHits G S K v e)

theorem port_hit_split (e : E) (hv : ∀ k ∈ K, Corner (toCubicPorts G) k.1 k.2) :
    allHits G S K e = ∑ v ∈ G.ends e, localHits G S K v e := by
  unfold allHits localHits
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    by_cases he : e ∈ k.2
    · have hP : k.1 ∈ G.ends e := (mem_ports G k.1 e).mp ((hv k hk).2 he)
      simp [he,Finset.sum_ite_eq',hP]
    · simp [he]
  · have H : (∑ v ∈ G.ends e, if v ∈ S ∧ v ∈ G.ends e then 1 else 0) =
        ∑ v ∈ G.ends e, if v ∈ S then 1 else 0 := by
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
    rw [H,← Finset.sum_filter,← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_comm]

theorem total_port_hits (hv : ∀ k ∈ K, Corner (toCubicPorts G) k.1 k.2) :
    (∑ e, allHits G S K e) = 2*K.card + 3*S.card := by
  unfold allHits
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ) (t := K),
      Finset.sum_comm (s := Finset.univ) (t := S)]
  congr 1
  · calc
      _ = ∑ _ ∈ K, 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hK := (hv k hk).1
        rw [← Finset.sum_filter]
        simpa using hK
      _ = _ := by simp [Nat.mul_comm]
  · calc
      _ = ∑ _ ∈ S, 3 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]
        simpa using G.cubic v
      _ = _ := by simp [Nat.mul_comm]

/-- At each interface the two local flags agree. This derives from XOR zero,
not from any choice of internal projection of a circuit. -/
theorem interface_flags_agree (e : E) {u v : V} (hne : u ≠ v)
    (huv : G.ends e = {u,v}) (hv : ∀ k ∈ K, Corner (toCubicPorts G) k.1 k.2)
    (hz : Even (allHits G S K e)) :
    Odd (localHits G S K u e) ↔ Odd (localHits G S K v e) := by
  rw [port_hit_split G S K e hv,huv,Finset.sum_insert (by simp [hne]),Finset.sum_singleton] at hz
  have E := Nat.even_add.mp hz
  simpa only [← Nat.not_even_iff_odd, E]

theorem flag_incidence_bound (hv : ∀ k ∈ K, Corner (toCubicPorts G) k.1 k.2)
    (hz : ∀ e, Even (allHits G S K e)) : 2*(flags G S K).card ≤ 2*K.card + 3*S.card := by
  classical
  have one (e : E) : (if e ∈ flags G S K then 2 else 0) ≤ allHits G S K e := by
    by_cases hf : e ∈ flags G S K
    · obtain ⟨v,hvEnd,hod⟩ : ∃ v ∈ G.ends e, Odd (localHits G S K v e) := by
        simpa [flags] using hf
      obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp (G.loopless e)
      have tc : v=a ∨ v=b := by simpa [he] using hvEnd
      have hh := interface_flags_agree G S K e hab he hv (hz e)
      have ha : Odd (localHits G S K a e) := tc.elim (fun h => h ▸ hod)
        (fun h => hh.mpr (h ▸ hod))
      have hb : Odd (localHits G S K b e) := hh.mp ha
      rw [if_pos hf,port_hit_split G S K e hv,he,Finset.sum_insert (by simp [hab]),Finset.sum_singleton]
      obtain ⟨k,hk⟩ := ha
      obtain ⟨l,hl⟩ := hb
      omega
    · simp [hf]
  have H := Finset.sum_le_sum (s := Finset.univ) fun e _ => one e
  rw [total_port_hits G S K hv] at H
  simpa [← Finset.sum_filter,Nat.mul_comm] using H

theorem star_count_even (hv : ∀ k ∈ K, Corner (toCubicPorts G) k.1 k.2)
    (hz : ∀ e, Even (allHits G S K e)) : Even S.card := by
  have E : Even (∑ e, allHits G S K e) := by
    classical
    generalize (Finset.univ : Finset E) = F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert e F h ih =>
      rw [Finset.sum_insert h]
      exact (hz e).add ih
  rw [total_port_hits G S K hv] at E
  obtain ⟨k,hk⟩ := E
  rw [Nat.even_iff]
  omega

end TIR2.V57.Geometry

#print axioms TIR2.V57.Geometry.port_hit_split
#print axioms TIR2.V57.Geometry.total_port_hits
#print axioms TIR2.V57.Geometry.interface_flags_agree
#print axioms TIR2.V57.Geometry.flag_incidence_bound
#print axioms TIR2.V57.Geometry.star_count_even
