import M06V76Counting
import M06V74ShortCycle

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06V76

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem endpoints_of_network (G : Network V E) :
    ∃ src dst : E → V, ∀ e, src e ≠ dst e ∧ G.ends e = {src e,dst e} := by
  have hh : ∀ e, ∃ a b, a ≠ b ∧ G.ends e = {a,b} := fun e => Finset.card_eq_two.mp (G.loopless e)
  choose src dst h using hh
  exact ⟨src,dst,h⟩

theorem reach_of_cuts (G : Network V E) (src dst : E → V)
    (ends : ∀ e, G.ends e = {src e,dst e})
    (conn : cutConnected G Finset.univ Finset.univ) :
    ∀ a b, Relation.ReflTransGen (dualAdj src dst) a b := by
  classical
  intro a b
  let U := Finset.univ.filter (fun v => Relation.ReflTransGen (dualAdj src dst) a v)
  have ha : a ∈ U := by simp [U, Relation.ReflTransGen.refl]
  by_contra hb
  have hb' : b ∉ U := by simpa [U] using hb
  have hu : U ≠ Finset.univ := by intro h; exact hb' (h ▸ Finset.mem_univ b)
  obtain ⟨e,_,he⟩ := conn U (Finset.subset_univ U) ⟨a,ha⟩ hu
  rw [ends] at he
  have closed (x y : V) (hx : x ∈ U) (hxy : dualAdj src dst x y) : y ∈ U := by
    have hh : Relation.ReflTransGen (dualAdj src dst) a x :=
      (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hh.tail hxy⟩
  have eqmem : src e ∈ U ↔ dst e ∈ U :=
    ⟨fun h => closed _ _ h ⟨e, Or.inl ⟨rfl,rfl⟩⟩,fun h => closed _ _ h ⟨e, Or.inr ⟨rfl,rfl⟩⟩⟩
  by_cases hs : src e ∈ U
  · have hin : ({src e,dst e}:Finset V) ⊆ U :=
      Finset.insert_subset_iff.mpr ⟨hs,Finset.singleton_subset_iff.mpr (eqmem.mp hs)⟩
    rw [Finset.inter_eq_right.mpr hin, ← ends, G.loopless] at he
    omega
  · have hnot : dst e ∉ U := fun hd => hs (eqmem.mpr hd)
    have hzero : U ∩ ({src e,dst e}:Finset V) = ∅ := by
      ext k
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,Finset.not_mem_empty, iff_false]
      rintro ⟨hk,rfl|rfl⟩
      · exact hs hk
      · exact hnot hk
    simp [hzero] at he

/-- v76.2 on the original Network and actual induced pentagons, once the
geometric step has shown exact two distinct positive pentagons per edge. -/
theorem network_pentagon_cover_impossible (G : Network V E)
    (conn : cutConnected G Finset.univ Finset.univ)
    (r : V → ℝ) (total : ∑ v,r v = 1) (F : Finset (Finset V)) (Fn : F.Nonempty)
    (sat : ∀ S∈F, M06.V74.Saturated G r S)
    (cyc : ∀ S∈F, M06.V74.Cycle G S)
    (five : ∀ S∈F, S.card = 5)
    (cover : ∀ e, ∃ p q : {S // S ∈ F}, p ≠ q ∧
      ∀ S : {S // S ∈ F}, e ∈ inside G S.val ↔ S = p ∨ S = q) :
    False := by
  classical
  obtain ⟨v₀,hv₀⟩ : (Finset.univ : Finset V).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at total
    norm_num at total
  obtain ⟨p₀,hp₀⟩ := Fn
  obtain ⟨src,dst,h⟩ := endpoints_of_network G
  choose left right hface using cover
  have ver (v : V) : atVertex src dst v = ports G v := by
    ext e
    simp [atVertex,ports,(h e).2,eq_comm]
  have fac (p : {S // S ∈ F}) : inFace left right p = inside G p.val := by
    ext e
    simp [inFace,(hface e).2 p,eq_comm]
  have both (v : V) (p : {S // S ∈ F}) :
      atFaceVertex src dst left right v p = inside G p.val ∩ ports G v := by
    rw [atFaceVertex,ver,fac,Finset.inter_comm]
  have memEquiv (v : V) (p : {S // S ∈ F}) :
      (atFaceVertex src dst left right v p).Nonempty ↔ v ∈ p.val := by
    constructor
    · rintro ⟨e,he⟩
      rw [both] at he
      exact (mem_inside_iff_endpoints G).mp (Finset.mem_inter.mp he).1
        ((mem_ports G v e).mp (Finset.mem_inter.mp he).2)
    · intro hv
      apply Finset.card_pos.mp
      rw [both]
      exact Nat.zero_lt_two.trans_le (le_of_eq (cyc p.val p.property v hv).symm)
  refine pentagon_cover_impossible src dst left right v₀ (⟨p₀,hp₀⟩ : {S // S ∈ F})
    (reach_of_cuts G src dst (fun e => (h e).2) conn) (fun e => (h e).1)
    (fun e => (hface e).1) (fun v => by rw [ver]; exact G.cubic v)
    (fun v p hv => by rw [both]; exact cyc p.val p.property v ((memEquiv v p).mp hv))
    (fun p => by rw [fac,(M06.V74.cycle_iff_edgecount G (sat p.val p.property).2.1).mp
      (cyc p.val p.property),five p.val p.property]) (fun v => 6 * r v) ?_ ?_
  · intro p
    have hset : Finset.univ.filter (fun v => (atFaceVertex src dst left right v p).Nonempty) =
        p.val := by ext v; simpa using memEquiv v p
    rw [hset, ← Finset.mul_sum]
    have hi := M06.V73.cost_count G r p.val
    have he := (M06.V74.cycle_iff_edgecount G (sat p.val p.property).2.1).mp (cyc p.val p.property)
    rw [he, five p.val p.property] at hi
    norm_num at hi
    linarith [(sat p.val p.property).2.2]
  · rw [← Finset.mul_sum,total,mul_one]

#print axioms endpoints_of_network
#print axioms reach_of_cuts
#print axioms network_pentagon_cover_impossible
end M06V76
