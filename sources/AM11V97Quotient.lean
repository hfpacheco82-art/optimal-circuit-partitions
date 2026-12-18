import AM11V97Cost
import AM11V97Glue

open scoped BigOperators
open TIR2.V88.Separators TIR2.AM11.V97

namespace CP07V97.AM11
noncomputable section
open Classical
set_option linter.unusedSectionVars false

local notation "Reach" => Relation.ReflTransGen

variable {V J : Type*} {T : SimpleGraph J} (P : Cells (V := V) T)

def cutTree (e : T.edgeSet) : SimpleGraph J := T \ SimpleGraph.fromEdgeSet ({e.val} : Set (Sym2 J))

theorem glued_cut_projects (e : T.edgeSet) {x y : V}
    (hx : DeleteTwo (P.interface e false) (P.interface e true) x)
    (hy : DeleteTwo (P.interface e false) (P.interface e true) y)
    (h : Reach (Link (glued P) (DeleteTwo (P.interface e false) (P.interface e true))) x y)
    {j k : J} (hj : P.owns j x) (hk : P.owns k y) :
    (cutTree e).Reachable j k := by
  let D := DeleteTwo (P.interface e false) (P.interface e true)
  have same {j k x} (hx : D x) (h₁ : P.owns j x) (h₂ : P.owns k x) : (cutTree e).Reachable j k := by
    by_cases hjk : j = k
    · subst k; exact SimpleGraph.Reachable.rfl
    · obtain ⟨f,c,hf,hx'⟩ := P.shared j k x hjk h₁ h₂
      have hfe : f.val ≠ e.val := by
        intro he
        have h := Subtype.ext he
        subst f
        rw [hx'] at hx
        cases c
        · exact hx.1 rfl
        · exact hx.2 rfl
      have H : T.Adj j k := by
        have ht := f.property
        rwa [hf] at ht
      apply SimpleGraph.Adj.reachable
      unfold cutTree
      rw [SimpleGraph.sdiff_adj,SimpleGraph.fromEdgeSet_adj]
      exact ⟨H,fun hm => hfe (hf.trans (Set.mem_singleton_iff.mp hm.1))⟩
  have step {x y} (h : Reach (Link (glued P) D) x y) (hx : D x) (hy : D y) :
      ∀ j k, P.owns j x → P.owns k y → (cutTree e).Reachable j k := by
    induction h with
    | refl => exact fun _ _ h₁ h₂ => same hx h₁ h₂
    | tail _ e ih =>
      intro j k hj hk
      obtain ⟨l,hl⟩ := e.2.2
      have ow := P.local_owns _ _ _ hl
      exact (ih e.1 j l hj ow.1).trans (same e.2.1 ow.2 hk)
  exact step h hx hy j k hj hk

variable (bridge : ∀ e : T.edgeSet, T.IsBridge e.val)
variable (L : SideLabels (gluedSplitSpec P bridge))

/-- The two values of a v88 side label are precisely the two connected
components after deleting the separator endpoints. Works for any valid labels. -/
theorem valid_labels_iff_reach (hT : T.Connected) (cub : Cubic (glued P)) (e : T.edgeSet)
    {x y : V} (hx : DeleteTwo (P.interface e false) (P.interface e true) x)
    (hy : DeleteTwo (P.interface e false) (P.interface e true) y) :
    L.side e x = L.side e y ↔
      Reach (Link (glued P) (DeleteTwo (P.interface e false) (P.interface e true))) x y := by
  let D := DeleteTwo (P.interface e false) (P.interface e true)
  let A := Link (glued P) D
  have noEP {x : V} (hx : D x) : ¬ Endpoint (gluedSplitSpec P bridge) e x :=
    fun h => h.elim hx.1 hx.2
  have sameBit {x y : V} (h : Reach A x y) : L.side e x = L.side e y := by
    induction h with
    | refl => rfl
    | tail _ hxy ih =>
      exact ih.trans (L.same e _ _ (noEP hxy.1) (noEP hxy.2.1) hxy.2.2)
  refine ⟨?_,sameBit⟩
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ha0,ha1,r1,r2,N,cover⟩ :=
    split_structure (glued P) (glued_symm P) cub (glued_biconn P hT) (glued_split P e (bridge e))
  have distinct : L.side e a ≠ L.side e b := by
    intro he
    have H := L.port e (P.interface e false) (.inl rfl) (L.side e a)
    obtain ⟨z,hz,uniq⟩ := H
    have E₁ : a = z := uniq a ⟨noEP ha,(ha0 a).mpr (.inr (.inl rfl)),rfl⟩
    have E₂ : b = z := uniq b ⟨noEP hb,(ha0 b).mpr (.inr (.inr rfl)),he.symm⟩
    exact N (E₁.trans E₂.symm ▸ Relation.ReflTransGen.refl)
  intro hxy
  rcases cover _ hx with h₁|h₁ <;> rcases cover _ hy with h₂|h₂
  · exact (reach_symm _ (glued_symm P) h₁).trans h₂
  · exact (distinct ((sameBit h₁).trans (hxy.trans (sameBit h₂).symm))).elim
  · exact (distinct ((sameBit h₂).trans (hxy.symm.trans (sameBit h₁).symm))).elim
  · exact (reach_symm _ (glued_symm P) h₁).trans h₂

/-- Each gluing vertex owns a point outside the two endpoints of any fixed
separator. For an incident edge this is the third point of its cell; for
a nonincident edge it follows from the interface ownership rule. -/
theorem owns_exterior (hne : ∀ j, ∃ x, P.owns j x)
    (e : T.edgeSet) (j : J) :
    ∃ x, P.owns j x ∧ DeleteTwo (P.interface e false) (P.interface e true) x := by
  by_cases h : j ∈ (e : Sym2 J)
  · obtain ⟨x,hx,h₁,h₂⟩ := P.third_vertex e j h
    exact ⟨x,hx,h₁,h₂⟩
  · obtain ⟨x,hx⟩ := hne j
    exact ⟨x,hx,fun h1 => h (P.interface_side _ _ _ (h1 ▸ hx)),
      fun h2 => h (P.interface_side _ _ _ (h2 ▸ hx))⟩

/-- Distinct sides in the gluing tree cannot have the same physical label. -/
theorem not_cutReach_ne_label (hT : T.Connected) (cub : Cubic (glued P)) (e : T.edgeSet)
    {j k : J} {x y : V}
    (hx : P.owns j x) (hy : P.owns k y)
    (hxd : DeleteTwo (P.interface e false) (P.interface e true) x)
    (hyd : DeleteTwo (P.interface e false) (P.interface e true) y)
    (h : ¬ (cutTree e).Reachable j k) : L.side e x ≠ L.side e y := by
  intro h'
  exact h (glued_cut_projects P e hxd hyd
    ((valid_labels_iff_reach P bridge L hT cub e hxd hyd).mp h') hx hy)

/-- Equality of labels in the physical separator is exactly reachability in
the gluing graph after deleting its corresponding edge. One direction is
physical path projection; the other follows because there are two physical
sides and a point on the opposite tree side can always be chosen. -/
theorem cutReach_iff_label (hT : T.Connected) (cub : Cubic (glued P)) (e : T.edgeSet)
    {j k : J} {x y : V}
    (hx : P.owns j x) (hy : P.owns k y)
    (hxd : DeleteTwo (P.interface e false) (P.interface e true) x)
    (hyd : DeleteTwo (P.interface e false) (P.interface e true) y) :
    (cutTree e).Reachable j k ↔ L.side e x = L.side e y := by
  refine ⟨?_,fun h => glued_cut_projects P e hxd hyd
    ((valid_labels_iff_reach P bridge L hT cub e hxd hyd).mp h) hx hy⟩
  intro hjk
  obtain ⟨a,b,hAB⟩ : ∃ a b, e.val = s(a,b) :=
    Sym2.ind (fun u v => ⟨u,v,rfl⟩) e.val
  have hno : ¬ (cutTree e).Reachable a b := by
    unfold cutTree
    have E := bridge e
    rw [hAB] at E ⊢
    exact (SimpleGraph.isBridge_iff.mp E).2
  have opposite : ∃ l, l ∈ (e : Sym2 J) ∧ ¬ (cutTree e).Reachable j l := by
    by_cases ha : (cutTree e).Reachable j a
    · exact ⟨b,by rw [hAB]; exact Sym2.mem_mk_right _ _,fun h => hno (ha.symm.trans h)⟩
    · exact ⟨a,by rw [hAB]; exact Sym2.mem_mk_left _ _,ha⟩
  obtain ⟨l,hl,hn⟩ := opposite
  obtain ⟨z,hz,hz0,hz1⟩ := P.third_vertex e l hl
  have A := not_cutReach_ne_label P bridge L hT cub e hx hz hxd ⟨hz0,hz1⟩ hn
  have B := not_cutReach_ne_label P bridge L hT cub e hy hz hyd ⟨hz0,hz1⟩
    (fun h => hn (hjk.trans h))
  exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ A B


def cellBits (hne : ∀ j, ∃ x, P.owns j x) (j : J) (e : T.edgeSet) : Bool :=
  L.side e (owns_exterior P hne e j).choose

theorem cellBits_eq_iff (hne : ∀ j, ∃ x, P.owns j x)
    (hT : T.Connected) (cub : Cubic (glued P)) (e : T.edgeSet) (j k : J) :
    cellBits P bridge L hne j e = cellBits P bridge L hne k e ↔ (cutTree e).Reachable j k :=
  (cutReach_iff_label P bridge L hT cub e
    (owns_exterior P hne e j).choose_spec.1 (owns_exterior P hne e k).choose_spec.1
    (owns_exterior P hne e j).choose_spec.2 (owns_exterior P hne e k).choose_spec.2).symm

theorem cellBits_of_owned (hne : ∀ j, ∃ x, P.owns j x)
    (hT : T.Connected) (cub : Cubic (glued P)) (e : T.edgeSet) {j : J} {x : V}
    (hx : P.owns j x) (he : ¬ Endpoint (gluedSplitSpec P bridge) e x) :
    cellBits P bridge L hne j e = L.side e x :=
  (cutReach_iff_label P bridge L hT cub e (owns_exterior P hne e j).choose_spec.1
    hx (owns_exterior P hne e j).choose_spec.2 ⟨fun h => he (.inl h),fun h => he (.inr h)⟩).mp
    SimpleGraph.Reachable.rfl

include bridge in
theorem every_pair_separated (hT : T.Connected) {j k : J} (ne : j ≠ k) :
    ∃ e : T.edgeSet, ¬ (cutTree e).Reachable j k := by
  obtain ⟨p,hp⟩ := (hT j k).exists_isPath
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ b _ hab tail =>
    let e : T.edgeSet := ⟨s(j,b),hab⟩
    refine ⟨e,?_⟩
    have H := hp.isTrail
    rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons,List.nodup_cons] at H
    have htail : (cutTree e).Reachable b k :=
      SimpleGraph.reachable_delete_edges_iff_exists_walk.mpr ⟨tail,H.1⟩
    have hn := (SimpleGraph.isBridge_iff.mp (bridge e)).2
    exact fun h => hn (h.trans htail.symm)

theorem cellBits_injective (hne : ∀ j, ∃ x, P.owns j x)
    (hT : T.Connected) (cub : Cubic (glued P)) :
    Function.Injective (cellBits P bridge L hne) := by
  intro j k he
  by_contra hn
  obtain ⟨e,hd⟩ := every_pair_separated bridge hT hn
  exact hd ((cellBits_eq_iff P bridge L hne hT cub e j k).mp (congrFun he e))

theorem cellBits_seen (hne : ∀ j, ∃ x, P.owns j x)
    (hT : T.Connected) (cub : Cubic (glued P)) (j : J) :
    ∃ c : Copy L, c.bits = cellBits P bridge L hne j := by
  obtain ⟨x,hx⟩ := hne j
  exact ⟨copyAt L x _ (fun e he => cellBits_of_owned P bridge L hne hT cub e hx he),rfl⟩

/-- At each original vertex any legal copy inhabits the bit-signature of
one of its owning cells. Unshared vertices force every coordinate;
a duplicated interface leaves one coordinate free, and its two cells
offer the two complementary values for that coordinate. -/
theorem copy_bits_owned_cell (hne : ∀ j, ∃ x, P.owns j x)
    (hT : T.Connected) (cub : Cubic (glued P)) (c : Copy L) :
    ∃ j, P.owns j c.orig ∧ c.bits = cellBits P bridge L hne j := by
  have invariant {j : J} (hj : P.owns j c.orig) (e : T.edgeSet)
      (he : ¬ Endpoint (gluedSplitSpec P bridge) e c.orig) :
      c.bits e = cellBits P bridge L hne j e :=
    (c.fixed e he).trans (cellBits_of_owned P bridge L hne hT cub e hj he).symm
  by_cases h : ∃ e, Endpoint (gluedSplitSpec P bridge) e c.orig
  · obtain ⟨e,he⟩ := h
    obtain ⟨a,b,hAB⟩ : ∃ a b, e.val = s(a,b) :=
      Sym2.ind (fun u v => ⟨u,v,rfl⟩) e.val
    have hA : a ∈ (e : Sym2 J) := by rw [hAB]; exact Sym2.mem_mk_left _ _
    have hB : b ∈ (e : Sym2 J) := by rw [hAB]; exact Sym2.mem_mk_right _ _
    have own (j : J) (hj : j ∈ (e : Sym2 J)) : P.owns j c.orig := by
      rcases he with he'|he'
      · exact he'.symm ▸ P.interface_owns e false j hj
      · exact he'.symm ▸ P.interface_owns e true j hj
    have hno : ¬ (cutTree e).Reachable a b := by
      unfold cutTree
      have E := bridge e
      rw [hAB] at E ⊢
      exact (SimpleGraph.isBridge_iff.mp E).2
    have diff : cellBits P bridge L hne a e ≠ cellBits P bridge L hne b e :=
      fun h => hno ((cellBits_eq_iff P bridge L hne hT cub e a b).mp h)
    have hbit : c.bits e = cellBits P bridge L hne a e ∨ c.bits e = cellBits P bridge L hne b e :=
      (by decide : ∀ x y z : Bool, y ≠ z → x = y ∨ x = z) _ _ _ diff
    have aux {j : J} (hj : j ∈ (e : Sym2 J)) (hb : c.bits e = cellBits P bridge L hne j e) :
        ∃ j, P.owns j c.orig ∧ c.bits = cellBits P bridge L hne j := by
      refine ⟨j,own j hj,?_⟩
      funext f
      by_cases hf : f = e
      · simpa [hf] using hb
      · exact invariant (own j hj) f
          (fun hf' => hf ((gluedSplitSpec P bridge).disjoint f e c.orig hf' he))
    exact hbit.elim (aux hA) (aux hB)
  · obtain ⟨j,hj⟩ := P.covers c.orig
    exact ⟨j,hj,funext (fun e => invariant hj e (fun he => h ⟨e,he⟩))⟩

end
end CP07V97.AM11

#print axioms CP07V97.AM11.cutReach_iff_label
#print axioms CP07V97.AM11.copy_bits_owned_cell
