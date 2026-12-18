import M08V88GraphSplit

namespace TIR2.V88.Separators

variable {V I : Type*}
local notation "Reach" => Relation.ReflTransGen
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} (L : SideLabels M)

noncomputable def bridgeCopy (i : I) (b : Bool) : Copy L := by
  classical
  refine ⟨M.left i, fun j => if j = i then b else L.side j (M.left i),?_⟩
  intro j hj
  have ne : j ≠ i := fun e => hj (.inl (congrArg M.left e.symm))
  simp [ne]

@[simp] theorem bridgeCopy_orig (i : I) (b : Bool) :
    (bridgeCopy L i b).orig = M.left i := rfl

@[simp] theorem bridgeCopy_bit (i : I) (b : Bool) : (bridgeCopy L i b).bits i = b := by
  classical
  simp [bridgeCopy]

theorem bridgeCopy_unique (i : I) {x : Copy L} (h : x.orig = M.left i) :
    bridgeCopy L i (x.bits i) = x := by
  classical
  apply Copy.ext' L (by simpa using h.symm)
  funext j
  by_cases e : j = i
  · subst j; simp
  · have neEP : ¬ Endpoint M j x.orig := fun hj => e (M.disjoint j i x.orig hj (.inl h))
    rw [x.fixed j neEP,h]
    simp [bridgeCopy,e]

/-- Paths may use core edges and just the auxiliary indices in a specified set. -/
def mixed (A : V → V → Prop) (P : I → Prop) (x y : Copy L) : Prop :=
  boundedCore L A x y ∨ ∃ i, P i ∧ aux L i x y

theorem mixed_mono {A : V → V → Prop} {P Q : I → Prop}
    (pq : ∀ i, P i → Q i) {x y : Copy L} (h : Reach (mixed L A P) x y) :
    Reach (mixed L A Q) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    apply ih.tail
    rcases e with e|⟨j,hj,e⟩
    · exact .inl e
    · exact .inr ⟨j,pq j hj,e⟩

/-- Retract onto a side of one bridge. Points on the other side collapse
to its unique incident endpoint. This removes excursions without
requiring a choice of simple path. -/
noncomputable def snap (i : I) (b : Bool) (x : Copy L) : Copy L :=
  if x.bits i = b then x else bridgeCopy L i b

theorem snap_of_side (i : I) (b : Bool) {x : Copy L} (hx : x.bits i = b) :
    snap L i b x = x := by simp [snap,hx]

theorem snap_bridge_fixed (i : I) (b : Bool) {x : Copy L} (hx : x.orig = M.left i) :
    snap L i b x = bridgeCopy L i b := by
  have hu := bridgeCopy_unique L i hx
  by_cases h : x.bits i = b
  · simpa [snap,h] using hu.symm
  · simp [snap,h]

theorem snap_edge {A : V → V → Prop} {P : I → Prop} (i : I) (b : Bool)
    {x y : Copy L} (h : mixed L A P x y) :
    Reach (mixed L A (fun j => P j ∧ j ≠ i)) (snap L i b x) (snap L i b y) := by
  have same {x y : Copy L} (hxy : x.bits i = y.bits i)
      (hm : mixed L A (fun j => P j ∧ j ≠ i) x y) :
      Reach (mixed L A (fun j => P j ∧ j ≠ i)) (snap L i b x) (snap L i b y) := by
    by_cases h₁ : x.bits i = b
    · simpa [snap,h₁,hxy.symm.trans h₁] using Relation.ReflTransGen.single hm
    · have h₂ : y.bits i ≠ b := fun he => h₁ (hxy.trans he)
      simp [snap,h₁,h₂]; exact Relation.ReflTransGen.refl
  rcases h with hc|⟨j,hP,haux⟩
  · exact same (congrFun hc.1.2 i) (.inl hc)
  · by_cases hji : j = i
    · subst j
      rw [snap_bridge_fixed L i b haux.1,snap_bridge_fixed L i b haux.2.1]
    · exact same (aux_other_bits L (Ne.symm hji) haux) (.inr ⟨j,⟨hP,hji⟩,haux⟩)

theorem erase_aux_same_bit {A : V → V → Prop} {P : I → Prop} (i : I)
    {x y : Copy L} (same : x.bits i = y.bits i) (h : Reach (mixed L A P) x y) :
    Reach (mixed L A (fun j => P j ∧ j ≠ i)) x y := by
  let b := x.bits i
  have hh : Reach (mixed L A (fun j => P j ∧ j ≠ i)) (snap L i b x) (snap L i b y) := by
    clear same
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih => exact ih.trans (snap_edge L i b he)
  simpa [snap,b,same] using hh

theorem mixed_reach_of_mask {A : V → V → Prop} {x y : Copy L}
    (S : Finset I) (same : ∀ i ∈ S, x.bits i = y.bits i) (h : Reach (enlarged L A) x y) :
    Reach (mixed L A (fun i => i ∉ S)) x y := by
  classical
  have hm : Reach (mixed L A (fun _ => True)) x y := by
    clear same
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      apply ih.tail
      rcases he with he|⟨j,hj⟩
      · exact .inl he
      · exact .inr ⟨j,trivial,hj⟩
  induction S using Finset.induction_on with
  | empty => exact mixed_mono L (fun _ _ => by simp) hm
  | @insert j S hj ih =>
    have hsub : ∀ i ∈ S, x.bits i = y.bits i := fun i hi => same i (Finset.mem_insert_of_mem hi)
    have hh := erase_aux_same_bit L j (same j (Finset.mem_insert_self _ _)) (ih hsub)
    exact mixed_mono L (fun i hi H => (Finset.mem_insert.mp H).elim hi.2 hi.1) hh

theorem core_reach_of_same_bits [Fintype I] {A : V → V → Prop} {x y : Copy L}
    (same : x.bits = y.bits) (h : Reach (enlarged L A) x y) :
    Reach (boundedCore L A) x y := by
  classical
  have hh := mixed_reach_of_mask L Finset.univ (fun j _ => congrFun same j) h
  clear h same

  induction hh with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih =>
    rcases he with he|⟨j,hj,_⟩
    · exact ih.tail he
    · exact (hj (Finset.mem_univ _)).elim

theorem bits_of_core_reach {A : V → V → Prop} {x y : Copy L}
    (h : Reach (boundedCore L A) x y) : x.bits = y.bits := by
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans he.1.2

/-- The extra labels are exactly the connected-component invariant, also
after opening any unselected edge whose deletion leaves the base connected. -/
theorem core_reach_iff_bits [Fintype I] (sym : Symmetric adj) {A : V → V → Prop}
    (ha : ∀ i, A (M.left i) (M.right i) ∧ A (M.right i) (M.left i))
    (hconn : ∀ u v, Reach (fun a b => adj a b ∧ A a b) u v) (x y : Copy L) :
    Reach (boundedCore L A) x y ↔ x.bits = y.bits :=
  ⟨bits_of_core_reach L, fun h => core_reach_of_same_bits L h
    (reach_lift L sym ha (hconn x.orig y.orig) x y rfl rfl)⟩

/-- Biconnectivity gives connectedness after deleting an edge of a cubic
simple graph. The alternate path is obtained in the graph without s. -/
theorem base_open_connected (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hst : adj s t) :
    ∀ u v, Reach (fun x y => adj x y ∧ Enabled s t x y) u v := by
  have sne : s ≠ t := fun e => irrefl s (e.symm ▸ hst)
  have pick : ∃ w, adj s w ∧ w ≠ t := by
    obtain ⟨a,b,c,hab,_,_,h⟩ := cub s
    by_cases e : a = t
    · exact ⟨b,(h b).mpr (.inr (.inl rfl)),fun eb => hab (e.trans eb.symm)⟩
    · exact ⟨a,(h a).mpr (.inl rfl),e⟩
  obtain ⟨w,hsw,hwt⟩ := pick
  have hws : w ≠ s := fun e => irrefl s (e ▸ hsw)
  have conv {x y : V} (h : Reach (Link adj (fun z => z ≠ s)) x y) :
      Reach (fun x y => adj x y ∧ Enabled s t x y) x y := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      exact ih.tail ⟨he.2.2,fun m => m.elim (fun h => he.1 h.1) (fun h => he.2.1 h.2)⟩
  have root (u : V) : Reach (fun x y => adj x y ∧ Enabled s t x y) s u := by
    by_cases eus : u = s
    · subst u; exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (r := fun x y => adj x y ∧ Enabled s t x y)
          (show adj s w ∧ Enabled s t s w from ⟨hsw,fun h => h.elim (fun h => hwt h.2)
            (fun h => sne h.1)⟩)).trans (conv (bc s w u hws eus))
  have rsymm {x y : V} (h : Reach (fun x y => adj x y ∧ Enabled s t x y) x y) :
      Reach (fun x y => adj x y ∧ Enabled s t x y) y x := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      exact (Relation.ReflTransGen.single (r := fun x y => adj x y ∧ Enabled s t x y) (show adj _ _ ∧ Enabled s t _ _ from
        ⟨sym he.1,fun h => h.elim (fun h => he.2 (.inr ⟨h.2,h.1⟩))
          (fun h => he.2 (.inl ⟨h.2,h.1⟩))⟩)).trans ih
  intro u v
  exact (rsymm (root u)).trans (root v)

/-- Opening the original edge does not disconnect any split component. -/
theorem opened_split_components [Fintype I] (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hst : adj s t)
    (nsel : ∀ i, ¬ Ends (M := M) s t i) (x y : Copy L) :
    Reach (boundedCore L (Enabled s t)) x y ↔ Reach (core L) x y := by
  have ha (i : I) : Enabled s t (M.left i) (M.right i) ∧ Enabled s t (M.right i) (M.left i) := by
    constructor
    · intro h
      exact nsel i (h.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.2.symm,h.1.symm⟩))
    · intro h
      exact nsel i (h.elim (fun h => .inr ⟨h.1.symm,h.2.symm⟩) (fun h => .inl ⟨h.2.symm,h.1.symm⟩))
  rw [core_reach_iff_bits L sym ha (base_open_connected sym irrefl cub bc hst)]
  constructor
  · intro hb
    have hh := (core_reach_iff_bits L sym
      (A := Enabled s t) ha (base_open_connected sym irrefl cub bc hst) x y).mpr hb
    clear hb
    induction hh with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih => exact ih.tail he.1
  · intro h
    induction h with
    | refl => rfl
    | tail _ he ih => exact ih.trans he.2

#print axioms core_reach_iff_bits
#print axioms opened_split_components
end TIR2.V88.Separators
