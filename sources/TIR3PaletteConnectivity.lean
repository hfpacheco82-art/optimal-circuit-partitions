import TIR3PhysicalPalettePaths

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 TIR2.CP07.V99 M06.Bridge
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph TIR3.PalettePathProjection TIR3.PhysicalPalettePaths

namespace TIR3.PaletteConnectivity
set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))

noncomputable abbrev H := meetGraph (fun v => v ∈ S) (totalPal S d cv)

theorem induced_reach_of_link {u v w : V} (hu : u ≠ w) (hv : v ≠ w)
    (p : Relation.ReflTransGen (Link (Adjacent G) (fun x => x ≠ w)) u v) :
    ((physical G (fun _ => True)).induce {x | x ≠ w}).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  revert hv
  induction p with
  | refl => intro hv; exact Reachable.rfl
  | @tail a b _ h ih =>
    intro hv
    have e : ((physical G (fun _ => True)).induce {x | x ≠ w}).Adj
        ⟨a,h.1⟩ ⟨b,hv⟩ := ⟨h.2.2.1,h.2.2.2.imp fun e he => ⟨trivial,he⟩⟩
    exact (ih h.1).trans e.reachable

include hc in
theorem connected_palette_graph (bc : Biconn (Adjacent G)) (ne : S.Nonempty) :
    (H S d cv).Connected := by
  obtain ⟨r,hr⟩ := ne
  letI : Nonempty V := ⟨r⟩
  letI : Nonempty {v // v ∈ S} := ⟨⟨r,hr⟩⟩
  constructor
  intro u v
  exact project_reachable (physical G (fun _ => True)) (fun w => w ∈ S) (totalPal S d cv)
    (palette_outside S d cv) (physical_palettes_meet L S d cv hc) u v
    (full_connected L bc u.val v.val)

include hc in
theorem connected_palette_after_delete (bc : Biconn (Adjacent G))
    (hS : 2 ≤ S.card) (z : {v // v ∈ S}) :
    ((H S d cv).induce {v | v ≠ z}).Connected := by
  have hex : (S.erase z.val).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem z.property]
    omega
  obtain ⟨r, hr⟩ := hex
  have hr' := mem_erase.mp hr
  let a : {w : {v // v ∈ S} // w ≠ z} :=
    ⟨⟨r,hr'.2⟩,fun h => hr'.1 (congrArg Subtype.val h)⟩
  let W := {x : V // x ≠ z.val}
  let D := (physical G (fun _ => True)).induce ({x | x ≠ z.val} : Set V)
  let PS := fun x : W => x.val ∈ S
  let PD := fun x : W => totalPal S d cv x.val
  let f : meetGraph PS PD →g ((H S d cv).induce {v | v ≠ z}) := {
    toFun := fun x => ⟨⟨x.val.val,x.property⟩,fun h => x.val.property (congrArg Subtype.val h)⟩
    map_rel' := by
      intro a b hab
      change a ≠ b ∧ ∃ c ∈ PD a.val, c ∈ PD b.val at hab
      refine ⟨fun h => hab.1 (Subtype.ext (Subtype.ext ?_)),hab.2⟩
      exact congrArg (fun w : {v : V // v ∈ S} => w.val) h }
  rw [connected_iff_exists_forall_reachable]
  refine ⟨a,?_⟩
  intro b
  let au : W := ⟨a.val.val,fun h => a.property (Subtype.ext h)⟩
  let bu : W := ⟨b.val.val,fun h => b.property (Subtype.ext h)⟩
  have reach : D.Reachable au bu :=
    induced_reach_of_link au.property bu.property (bc z.val au.val bu.val au.property bu.property)
  have project := project_reachable D PS PD
    (fun x hx => palette_outside S d cv x.val hx)
    (fun {x y} h => physical_palettes_meet L S d cv hc (u := x.val) (v := y.val) h)
    ⟨au,a.val.property⟩ ⟨bu,b.val.property⟩ reach
  exact project.map f

end TIR3.PaletteConnectivity

#print axioms TIR3.PaletteConnectivity.induced_reach_of_link
#print axioms TIR3.PaletteConnectivity.connected_palette_graph
#print axioms TIR3.PaletteConnectivity.connected_palette_after_delete
