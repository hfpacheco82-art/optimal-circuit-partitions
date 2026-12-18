import M08V88ActualCube
import M08V87Singleton
open scoped BigOperators
open TIR2.V57.Geometry TIR2.V88.Separators TIR2.V80
namespace TIR2.V87.NetworkOpening
noncomputable section
universe u v w
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {s t : V} {q : E}
variable (ell : Labels G s t q) (hst : s ≠ t) (he : G.ends q={s,t})
variable (o : BipolarData (incidence ell hst he))

theorem physical_is_excess (L : SelectorMasks (incidence ell hst he))
    {e : E} {v : V} {i : Fin 3} (h : (ell.edge v i).val=e) :
    PhysicalReadout.physical ell hst he o L e = readExcess L v i := by
  rw [PhysicalReadout.physical_eq ell hst he o L h]
  simp only [PhysicalReadout.atIncidence,SelectorMasks.propagation,Raw.excess,
    Raw.fullFlag, Raw.total,SelectorMasks.raw,← SelectorMasks.project_add,SelectorMasks.project_filter]
  rfl

variable {I : Type w} [Fintype I] [DecidableEq I]

theorem physical_mix (P : (I → Bool) → SelectorMasks (incidence ell hst he))
    (p : I → ℝ) (h0 : ∀ i,0≤p i) (h1 : ∀ i,p i≤1) (e : E) :
    PhysicalReadout.physical ell hst he o (mixSelector P p h0 h1) e =
      ∑ b : I → Bool, TIR2.M08.V88.weight p b * PhysicalReadout.physical ell hst he o (P b) e := by
  obtain ⟨v,i,h⟩ := label_exists ell e
  simp_rw [physical_is_excess ell hst he o _ h]
  exact mix_read P p h0 h1 v i

def subSplit (M : SplitSpec (I := I) (Adjacent G)) (b : I → Bool) :
    SplitSpec (I := {i : I // b i=true}) (Adjacent G) where
  left i := M.left i
  right i := M.right i
  distinct i := M.distinct i
  edge i := M.edge i
  disjoint i j x hi hj := Subtype.ext (M.disjoint i j x hi hj)

theorem endpoints_injective (M : SplitSpec (I := I) (Adjacent G))
    (e : I → E) (hE : ∀ i, G.ends (e i)={M.left i,M.right i}) :
    Function.Injective e := by
  intro i j h
  have hh : ({M.left i,M.right i} : Finset V) = {M.left j,M.right j} := by rw [← hE,← hE,h]
  have hm : M.left i ∈ ({M.left j,M.right j} : Finset V) := hh ▸ (by simp)
  exact M.disjoint i j _ (.inl rfl) (by simpa using hm)

/-- The coordinate law uses exactly the two local LP fibres with literal masks. The
family hypothesis below can be discharged by the graph partition construction. -/
theorem full_cube_of_graph_witnesses
    (e : I ↪ E)
    (P : (I → Bool) → SelectorMasks (incidence ell hst he))
    (hP : ∀ b, FullRows (P b))
    (hread : ∀ b j, PhysicalReadout.physical ell hst he o (P b) (e j) = TIR2.M08.V88.bits b j)
    (hoff : ∀ b e', e' ∉ Set.range e → PhysicalReadout.physical ell hst he o (P b) e'=0) :
    (fun z i => PhysicalReadout.physical ell hst he o z (e i)) ''
      {z : SelectorMasks (incidence ell hst he) | FullRows z ∧
        ∀ e', e' ∉ Set.range e → PhysicalReadout.physical ell hst he o z e'=0}
      = {p : I → ℝ | ∀ i, p i ∈ Set.Icc (0:ℝ) 1} := by
  ext p
  constructor
  · rintro ⟨z,_,rfl⟩ i
    exact ⟨PhysicalReadout.physical_nonneg ell hst he o z (e i),
      PhysicalReadout.physical_le_one ell hst he o z (e i)⟩
  · intro hp
    have H (i : I) : p i ∈ Set.Icc (0:ℝ) 1 := hp i
    let h0 : ∀ i,0≤p i := fun i => (H i).1
    let h1 : ∀ i,p i≤1 := fun i => (H i).2
    let z := mixSelector P p h0 h1
    refine ⟨z,⟨mixSelector_full P hP p h0 h1,?_⟩,?_⟩
    · intro e' he'
      change PhysicalReadout.physical ell hst he o (mixSelector P p h0 h1) e'=0
      rw [physical_mix ell hst he o]
      simp_rw [hoff _ _ he',mul_zero,Finset.sum_const_zero]
    · funext i
      change PhysicalReadout.physical ell hst he o (mixSelector P p h0 h1) (e i) = _
      rw [physical_mix ell hst he o]
      simp_rw [hread]
      exact TIR2.M08.V88.weight_marginal p i

/-- Realise the projected cube for an arbitrary indexed subset of physical
adjacent separators other than the opened edge. This makes no claim that the
complete face is a cube. -/
theorem full_network_cube (M : SplitSpec (I := I) (Adjacent G)) (bc : Biconn (Adjacent G))
    (hopen : ∀ i,¬ Ends (M := M) s t i) (e : I ↪ E)
    (hE : ∀ i,G.ends (e i)={M.left i,M.right i}) :
    (fun z i => PhysicalReadout.physical ell hst he o z (e i)) ''
      {z : SelectorMasks (incidence ell hst he) | FullRows z ∧
        ∀ e', e' ∉ Set.range e → PhysicalReadout.physical ell hst he o z e'=0}
      = {p : I → ℝ | ∀ i,p i ∈ Set.Icc (0:ℝ) 1} := by
  classical
  have H (b : I → Bool) : ∃ L : SelectorMasks (incidence ell hst he), FullRows L ∧
      ∀ e',PhysicalReadout.physical ell hst he o L e' =
        if ∃ j : I,b j=true ∧ e'=e j then 1 else 0 := by
    obtain ⟨L,hL,hRead⟩ := selector_graph_partition_exists ell hst he (subSplit M b) bc
      (fun j => hopen j.val) o
    refine ⟨L,hL,fun e' => ?_⟩
    rw [hRead]
    have h : (∃ j : {i : I // b i=true},
        G.ends e' = {(subSplit M b).left j,(subSplit M b).right j}) ↔
        ∃ j : I,b j=true ∧ e'=e j := by
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨j.val,j.property,G.simple (hj.trans (hE j.val).symm)⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨⟨j,hj⟩,hE j⟩
    simp only [h]
  choose P hP using H
  refine full_cube_of_graph_witnesses ell hst he o e P (fun b => (hP b).1) ?_ ?_
  · intro b i
    rw [(hP b).2]
    have h : (∃ j,b j = true ∧ e i = e j) ↔ b i = true := by
      constructor
      · rintro ⟨j,hj,hij⟩
        exact e.injective hij ▸ hj
      · intro hi
        exact ⟨i,hi,rfl⟩
    simp [h,TIR2.M08.V88.bits]
  · intro b e' ho
    rw [(hP b).2,if_neg]
    rintro ⟨j,_,hj⟩
    exact ho ⟨j,hj.symm⟩

end
end TIR2.V87.NetworkOpening
