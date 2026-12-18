import TIR3NonseparatorConnected
import TIR3MinorityAdvance
import TIR3OpeningTransport

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree

namespace TIR3.GlobalTightness

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}

theorem graph_spread (adj : V → V → Prop) (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) (T : V → V → Prop) (Ts : Symmetric T)
    (propagate : ∀ a b v, T a b → adj a v → ¬ SplitEdge adj a v → T a v)
    {s t : V} (base : T s t) :
    ∀ a v, adj a v → ¬ SplitEdge adj a v → T a v := by
  intro a v
  have P : ∀ y, TIR3.NonseparatorConnected.Clean adj s y →
      ∀ w, adj y w → ¬ SplitEdge adj y w → T y w := by
    intro y path
    induction path with
    | refl => exact fun w h hs => propagate s t w base h hs
    | tail _ step ih =>
      have H := Ts (ih _ step.1 step.2)
      exact fun w h hs => propagate _ _ w H h hs
  exact P a (TIR3.NonseparatorConnected.nonseparator_connected adj sym irr cub bc s a) v

/-- All edges except eligible separators have active mass one. Uses only
the incidence-row inequalities of the reduced problem. -/
theorem all_noneligible_tight (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q : E) (s t : V) (st : s ≠ t)
    (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (hne : ∀ i, (C i).Nonempty)
    (hopen : ∀ i f, ∑ p ∈ C i, openSig L q p f = 0)
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s q = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1) :
    ∀ (f : E) (a b : V), G.ends f = {a,b} →
      (f = q ∨ ¬ SplitEdge (Adjacent G) a b) → mass L C z a f = 1 := by
  classical
  have closed (i : I) := TIR3.OpeningTransport.close_column L q s t st hq (C i) (hopen i) (hbal i)
  let T (a b : V) := Adjacent G a b ∧ ∃ f, G.ends f = {a,b} ∧ mass L C z a f = 1
  have ts : Symmetric T := by
    rintro a b ⟨hb,f,he,ht⟩
    exact ⟨adjacent_symm G hb,f,he.trans (Finset.pair_comm _ _),
      (endpoint_mass L C z f a b hb.1 he (fun i => closed i f)).symm.trans ht⟩
  have step (a b v : V) (h : T a b) (av : Adjacent G a v)
      (ns : ¬ SplitEdge (Adjacent G) a v) : T a v := by
    by_cases bv : v = b
    · exact bv.symm ▸ h
    obtain ⟨ab,e,he,he1⟩ := h
    have av0 := av
    obtain ⟨avNe,f,hf⟩ := av0
    have nonSep : Conn (Adjacent G) (DeleteTwo a v) := by
      by_contra hn
      exact ns ⟨av,hn⟩
    obtain ⟨ell,o,hl,hr,read⟩ := TIR3.MinorityAdvance.minority_numbering ab.1 he av bv hf bc nonSep
    have h := (TIR3.PhysicalTightness.transport_physical L C z e a b ab.1 he ell o hl hr
      hne closed hz hcov ((reduced_incidence_iff L C z).mp hodd) he1 opt).1 v
    have hV : mass L C z v f = 1 := read ▸ h
    exact ⟨av,f,hf,(endpoint_mass L C z f a v av.1 hf (fun i => closed i f)).trans hV⟩
  have H := graph_spread (Adjacent G) (netSym (G := G)) (netIrr (G := G))
    (cubic_numbering (numbering (Classical.choose (exists_bipolar_open_full st hq bc))))
    bc T ts step (s := s) (t := t) ⟨⟨st,q,hq⟩,q,hq,htight⟩
  intro f a b he hcase
  have ab : a ≠ b := by
    intro eq
    have hh := G.loopless f
    rw [he,eq] at hh
    simp at hh
  rcases hcase with eq|hn
  · subst f
    have hh : a ∈ G.ends q := by rw [he]; simp
    rw [hq] at hh
    rcases Finset.mem_insert.mp hh with rfl|hh
    · exact htight
    · rw [Finset.mem_singleton.mp hh]
      exact (endpoint_mass L C z q s t st hq (fun i => closed i q)).symm.trans htight
  · obtain ⟨_,g,hg,Hg⟩ := H a b ⟨ab,f,he⟩ hn
    have eq := G.simple (hg.trans he.symm)
    exact eq ▸ Hg

end TIR3.GlobalTightness

#print axioms TIR3.GlobalTightness.all_noneligible_tight
