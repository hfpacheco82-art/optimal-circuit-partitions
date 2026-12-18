import TIR3RepeatedPairColour
import TIR3NumberingRoundtrip

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph TIR3.TricolourGraph TIR3.PhysicalPalettePaths
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.PhysicalPairSeparation TIR3.RepeatedPairColour

namespace TIR3.SeparatorSides
set_option linter.unusedSectionVars false

theorem same_side_reaches {V I : Type*} {A : V → V → Prop} (sym : Symmetric A) (bc : Biconn A)
    (M : SplitSpec (I := I) A) (B : SideLabels M) (i : I) {a b : V}
    (ha : ¬ Endpoint M i a) (hb : ¬ Endpoint M i b)
    (ua : A (M.left i) a) (vb : A (M.right i) b)
    (eq : B.side i a = B.side i b) :
    Relation.ReflTransGen (Link A (DeleteTwo (M.left i) (M.right i))) a b := by
  have ha' : DeleteTwo (M.left i) (M.right i) a := ⟨fun h => ha (.inl h),fun h => ha (.inr h)⟩
  obtain ⟨z,hz,haz,hzv⟩ := reach_contact A bc (M.distinct i) ha'
  let P (x : V) := B.side i a = B.side i x
  have side : P z := reach_closed A haz (Q := P) rfl (by
    intro x y hxy hax
    exact hax.trans (B.same i x y (fun h => h.elim hxy.1.1 hxy.1.2)
      (fun h => h.elim hxy.2.1.1 hxy.2.1.2) hxy.2.2))
  obtain ⟨y,_,unique⟩ := B.port i (M.right i) (.inr rfl) (B.side i a)
  have he : z = b :=
    (unique z ⟨fun h => h.elim hz.1 hz.2,sym hzv,side.symm⟩).trans
      (unique b ⟨hb,vb,eq.symm⟩).symm
  exact he ▸ haz

variable {V E C I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))

include hc in
/-- The non-pair ports of the same physical side carry the same active
colour. This is the duplicated-edge step of cell monochromaticity. -/
theorem side_colours_agree (bc : Biconn (Adjacent G))
    (M : SplitSpec (I := I) (Adjacent G)) (B : SideLabels M) (i : I)
    {u v : {x : V // x ∈ S}} (hu : u.val = M.left i) (hv : v.val = M.right i)
    (e : (J L q S d cv).Adj u.val v.val)
    (pair : ∀ x : {x : V // x ∈ S}, componentOf L q S d cv x = componentOf L q S d cv u →
      x = u ∨ x = v)
    (tree : (incidence (row (componentOf L q S d cv)
      (fun x => totalPal S d cv x.val))).IsTree)
    {j k : Fin 3}
    (hj : ¬ Endpoint M i (other L u.val j)) (hk : ¬ Endpoint M i (other L v.val k))
    (eq : B.side i (other L u.val j) = B.side i (other L v.val k))
    {c₁ c₂ : C} (h₁ : c₁ ∈ active (colour S d cv u) j) (h₂ : c₂ ∈ active (colour S d cv v) k) :
    c₁ = c₂ := by
  have adj_port (x : V) (a : Fin 3) : Adjacent G x (other L x a) :=
    ⟨(other_spec L x a).2.symm,L.port x a,port_ends_exact L x a⟩
  have p := same_side_reaches (TIR2.AM13.Tree.netSym (G := G)) bc M B i hj hk
    (hu ▸ adj_port u.val j) (hv ▸ adj_port v.val k) eq
  have hs₁ : other L u.val j ∉ ({u.val,v.val} : Finset V) := by
    simpa [Endpoint,hu,hv] using hj
  have hs₂ : other L v.val k ∉ ({u.val,v.val} : Finset V) := by
    simpa [Endpoint,hu,hv] using hk
  let R := row (componentOf L q S d cv) (fun x => totalPal S d cv x.val)
  have hvK : componentOf L q S d cv v = componentOf L q S d cv u :=
    Subtype.ext (ConnectedComponent.sound e.symm.reachable)
  have row_mem (w : {x : V // x ∈ S}) (hw : componentOf L q S d cv w = componentOf L q S d cv u)
      (a : Fin 3) {c : C} (h : c ∈ active (colour S d cv w) a) :
      c ∈ R (componentOf L q S d cv u) := by
    refine mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,?_⟩
    simpa [totalPal,w.property] using active_subset _ _ h
  by_contra hn
  exact no_join_after_pair L q S d cv hc _ pair tree hs₁ hs₂
    (row_mem u rfl j h₁) (row_mem v hvK k h₂) hn
    (label_at_other L S d cv hc u j h₁) (label_at_other L S d cv hc v k h₂)
    (link_mono (Adjacent G) (fun x hx => by simpa [DeleteTwo,hu,hv] using hx) p)

end TIR3.SeparatorSides

#print axioms TIR3.SeparatorSides.side_colours_agree
