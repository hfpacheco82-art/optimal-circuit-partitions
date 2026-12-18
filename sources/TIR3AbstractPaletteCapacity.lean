import TIR3GraphRedundancy
import TIR3PaletteAccumulation
import TIR3PaletteExploration

namespace TIR3.AbstractPaletteCapacity
open Finset SimpleGraph
open TIR3.ExplorationEdges TIR3.GraphRedundancy TIR3.PaletteAccumulation
open TIR3.PaletteExploration

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Large-component palette bound with explicit local incidence inputs.
To apply it to the article, derive these inputs from the physical circuit
colouring. The order and its redundancy are proved for G, not assumed. -/
theorem large_component (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hi : ∀ v, G.degree v ≤ 3) (hnc : ∃ v, G.degree v ≤ 2)
    (pal : V → Finset C) (label : V → V → Finset C)
    (hsmall : ∀ v, G.degree v ≤ 2 → (pal v).card ≤ 3)
    (hall : ∀ v, (pal v).card ≤ 4)
    (hlabel : ∀ {v u}, G.Adj v u → (label v u).card = 3 ∧
      label v u ⊆ pal v ∧ label v u ⊆ pal u)
    (hcover : ∀ {v u w}, G.degree v = 3 → G.Adj v u → G.Adj v w → u ≠ w →
      pal v ⊆ label v u ∪ label v w) :
    ((univ : Finset V).biUnion pal).card ≤ Fintype.card V := by
  classical
  obtain ⟨r,key,hkey,hroot,hr,hpred,hred⟩ :=
    graph_exploration_lower_bound G hc hn hi hnc
  let good := fun v => 2 ≤ (earlier G key v).card
  let charged := fun v => G.degree v = 3 ∧ ¬ good v
  let cost := fun v : V => (if v = r then 3 else 0) + (if charged v then 1 else 0)
  have old {v u : V} (hu : key u < key v) : pal u ⊆ seen key pal (key v) := by
    intro x hx
    exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, hx⟩
  have hstep (v : V) : ((seen key pal (key v)) ∪ pal v).card ≤
      (seen key pal (key v)).card + cost v := by
    by_cases hv : v = r
    · subst v
      have hp := hsmall r hroot
      have hu := card_union_le (s := seen key pal (key r)) (t := pal r)
      simp [cost]
      split <;> omega
    · obtain ⟨u, hadj, hku⟩ := hpred v hv
      obtain ⟨he, hsubv, hsubu⟩ := hlabel hadj
      by_cases hl : G.degree v ≤ 2
      · have heq := eq_of_subset_of_card_le hsubv (by rw [he]; exact hsmall v hl)
        have hpal := heq ▸ hsubu.trans (old hku)
        rw [union_eq_left.mpr hpal]
        omega
      · have h3 : G.degree v = 3 := by have := hi v; omega
        by_cases hg : good v
        · have hh : 1 < (earlier G key v).card := hg
          obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hh
          have hx' := mem_filter.mp hx
          have hy' := mem_filter.mp hy
          have ha := (G.mem_neighborFinset v x).mp hx'.1
          have hb := (G.mem_neighborFinset v y).mp hy'.1
          have heq := no_new_colour (seen key pal (key v)) (pal v) (label v x) (label v y)
            ((hlabel ha).2.2.trans (old hx'.2)) ((hlabel hb).2.2.trans (old hy'.2))
            (hcover h3 ha hb hxy)
          rw [heq]
          omega
        · have hpay := one_new_colour (seen key pal (key v)) (pal v) (label v u)
            (hsubu.trans (old hku)) hsubv he (hall v)
          simpa [cost, hv, charged, h3, hg] using hpay
  have hunion := accumulated_card_le_sum key hkey pal cost hstep
  have hlo (v : V) : 1 ≤ G.degree v := by
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨u, hu, _⟩ := TIR3.RootedExploration.adjacent_predecessor G hc (Ne.symm hw)
    exact (G.degree_pos_iff_exists_adj v).mpr ⟨u,hu⟩
  have htot := class_card_sum G hlo hi
  have hs : (∑ v, cost v) = 3 + (univ.filter charged).card := by
    change (∑ v : V, ((if v = r then 3 else 0) + (if charged v then 1 else 0))) = _
    rw [sum_add_distrib, ← sum_filter (p := charged)]
    simp
  have hpart := filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset V).filter fun v => G.degree v = 3) good
  rw [filter_filter, filter_filter] at hpart
  change multipleEarlier G key + (univ.filter charged).card = degreeCount G 3 at hpart
  rw [hs] at hunion
  omega

end TIR3.AbstractPaletteCapacity

#print axioms TIR3.AbstractPaletteCapacity.large_component
