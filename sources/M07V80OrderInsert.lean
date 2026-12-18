import M07V80OrderEar
import M07V80OrderCount

open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

structure PartialOrderData (K : Finset V) (f : V → ℕ) (s u t : V) : Prop where
  sm : s ∈ K
  um : u ∈ K
  tm : t ∈ K
  su : s ≠ u
  ut : u ≠ t
  st : s ≠ t
  inj : ∀ a ∈ K, ∀ b ∈ K, f a = f b → a = b
  first : ∀ v ∈ K, v ≠ s → f s < f v
  last : ∀ v ∈ K, v ≠ t → f v < f t
  penult : ∀ v ∈ K, v ≠ t → v ≠ u → f v < f u
  preceding : ∀ v ∈ K, v ≠ s → ∃ w ∈ K, Adjacent G w v ∧ f w < f v
  following : ∀ v ∈ K, v ≠ t → ∃ w ∈ K, Adjacent G v w ∧ f v < f w

structure RankedSegment (K M : Finset V) (g : V → ℕ) (k : ℕ) (p q : V) : Prop where
  nonempty : M.Nonempty
  disjoint : Disjoint K M
  below : ∀ v ∈ M, g v + 1 < k
  inj : ∀ a ∈ M, ∀ b ∈ M, g a = g b → a = b
  left : ∀ v ∈ M, Adjacent G p v ∨ ∃ w ∈ M, Adjacent G w v ∧ g w < g v
  right : ∀ v ∈ M, Adjacent G v q ∨ ∃ w ∈ M, Adjacent G v w ∧ g v < g w

/-- Each old rank is multiplied by k. All new ranks lie strictly between
the scaled ranks of the earlier attachment and the next old vertex. -/
theorem insert_ranked_segment (K M : Finset V) (f g : V → ℕ) {k : ℕ}
    {s u t p q : V} (o : PartialOrderData G K f s u t)
    (seg : RankedSegment G K M g k p q)
    (hp : p ∈ K) (hq : q ∈ K) (hpq : f p < f q) (hpu : f p < f u) :
    ∃ f', PartialOrderData G (K ∪ M) f' s u t := by
  let f' (v : V) := if v ∈ K then k * f v else k * f p + (g v + 1)
  have hk : 0 < k := by obtain ⟨v,hv⟩ := seg.nonempty; have := seg.below v hv; omega
  have kv {a b : ℕ} (h : a < b) : k * a < k * b := Nat.mul_lt_mul_of_pos_left h hk
  have old {v : V} (hv : v ∈ K) : f' v = k*f v := if_pos hv
  have fresh {v : V} (hv : v ∈ M) : f' v = k*f p+(g v+1) :=
    if_neg (fun h => Finset.disjoint_left.mp seg.disjoint h hv)
  have between {v : V} (hv : v ∈ M) :
      k*f p < f' v ∧ f' v < k*(f p+1) := by
    rw [fresh hv,Nat.mul_add,Nat.mul_one]
    have := seg.below v hv
    omega
  have before {a b : V} (ha : a ∈ K) (hb : b ∈ K) (h : f a < f b) :
      f' a < f' b := by rw [old ha,old hb]; exact kv h
  have above {v a : V} (hv : v ∈ M) (ha : a ∈ K) (h : f p < f a) :
      f' v < f' a := by
    rw [old ha]
    exact (between hv).2.trans_le (Nat.mul_le_mul_left k (by omega))
  have below {v a : V} (hv : v ∈ M) (ha : a ∈ K) (h : f a ≤ f p) :
      f' a < f' v := by
    rw [old ha]
    exact (Nat.mul_le_mul_left k h).trans_lt (between hv).1
  have neword {v w : V} (hv : v ∈ M) (hw : w ∈ M) (h : g v < g w) :
      f' v < f' w := by rw [fresh hv,fresh hw]; omega
  have rank_inj : ∀ a ∈ K∪M, ∀ b ∈ K∪M, f' a = f' b → a = b := by
    intro a ha b hb heq
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · apply o.inj a ha b hb
      rcases lt_trichotomy (f a) (f b) with h|h|h
      · exact ((before ha hb h).ne heq).elim
      · exact h
      · exact ((before hb ha h).ne heq.symm).elim
    · rcases le_or_gt (f a) (f p) with h|h
      · exact ((below hb ha h).ne heq).elim
      · exact ((above hb ha h).ne heq.symm).elim
    · rcases le_or_gt (f b) (f p) with h|h
      · exact ((below ha hb h).ne heq.symm).elim
      · exact ((above ha hb h).ne heq).elim
    · apply seg.inj a ha b hb
      rw [fresh ha,fresh hb] at heq
      omega
  refine ⟨f',⟨Finset.mem_union_left _ o.sm,Finset.mem_union_left _ o.um,
    Finset.mem_union_left _ o.tm,o.su,o.ut,o.st,rank_inj,?_,?_,?_,?_,?_⟩⟩
  · intro v hv hne
    rcases Finset.mem_union.mp hv with hv|hv
    · exact before o.sm hv (o.first v hv hne)
    · apply below hv o.sm
      by_cases h : p=s
      · simp [h]
      · exact (o.first p hp h).le
  · intro v hv hne
    rcases Finset.mem_union.mp hv with hv|hv
    · exact before hv o.tm (o.last v hv hne)
    · apply above hv o.tm
      by_contra hn
      push_neg at hn
      exact (not_lt_of_ge hn) (hpq.trans_le (by by_cases h : q=t
                                                · simp [h]
                                                · exact (o.last q hq h).le))
  · intro v hv hnt hnu
    rcases Finset.mem_union.mp hv with hv|hv
    · exact before hv o.um (o.penult v hv hnt hnu)
    · exact above hv o.um hpu
  · intro v hv hn
    rcases Finset.mem_union.mp hv with hv|hv
    · obtain ⟨w,hw,ha,hr⟩ := o.preceding v hv hn
      exact ⟨w,Finset.mem_union_left _ hw,ha,before hw hv hr⟩
    · rcases seg.left v hv with h|⟨w,hw,ha,hr⟩
      · exact ⟨p,Finset.mem_union_left _ hp,h,below hv hp le_rfl⟩
      · exact ⟨w,Finset.mem_union_right _ hw,ha,neword hw hv hr⟩
  · intro v hv hn
    rcases Finset.mem_union.mp hv with hv|hv
    · obtain ⟨w,hw,ha,hr⟩ := o.following v hv hn
      exact ⟨w,Finset.mem_union_left _ hw,ha,before hv hw hr⟩
    · rcases seg.right v hv with h|⟨w,hw,ha,hr⟩
      · exact ⟨q,Finset.mem_union_left _ hq,h,above hv hq hpq⟩
      · exact ⟨w,Finset.mem_union_right _ hw,ha,neword hv hw hr⟩

#print axioms insert_ranked_segment
end TIR2.V80
