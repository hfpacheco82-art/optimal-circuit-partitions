import TIR3CellOccurrence
import TIR3ExactResidual
import TIR3SplitFrame
import TIR3SeparatorSides
import AM13SplitTree

open Finset SimpleGraph
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.AM13.Colour
open TIR2.V80 TIR2.V88.Separators TIR2.V87.AM13
open TIR3.PhysicalPortGraph TIR3.TricolourGraph TIR3.PhysicalPalettePaths
open TIR3.PhysicalPalettePairs TIR3.PaletteIncidenceGraph TIR3.PalettePairs
open TIR3.NumberingRoundtrip TIR3.CellOccurrence TIR3.SplitFrame TIR3.RepeatedPairColour
open TIR2.AM13.Tree TIR3.PairPortLocal

namespace TIR3.CellPaint
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E C I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {G : Network V E} (L : Labelling G) (q : E) (S : Finset V)
variable (d : C → CompressedData (G := G) S)
variable (cv : ∀ p : CompressedOcc G S, ∃! c, dataBit S (d c) p = true)
variable (hc : ∀ c, IsLiteralCircuit L (toPointSet (reconstruct S (d c))))
local notation "F" => J L q S d cv
local notation "N" => fromLabelling L
variable {M : SplitSpec (I := I) (Adjacent G)} (B : SideLabels M)
variable (covered : ∀ w, w ∈ S ↔ ∃ i, Endpoint M i w)
variable (joined : ∀ i : I, (J L q S d cv).Adj (M.left i) (M.right i))
variable (card : ∀ k : SelectedComponent L q S d cv, (fibre (componentOf L q S d cv) k).card = 2)
variable (ho : ∀ (u : {x : V // x ∈ S}) (a : Fin 3),
  L.port u.val a = q → (active (colour S d cv u) a).card ≤ 1)

noncomputable def paint (x : Copy B) : C :=
  if h : x.orig ∈ S then colour S d cv ⟨x.orig,h⟩ (copySlot L B x)
  else TIR3.PhysicalColours.owner S d cv (.inr (Quot.mk _ ⟨x.orig,h⟩))

private theorem hasPoint_selected : ∀ a : Mask, ∀ k : Fin 4, hasPoint a k = selected a k := by decide

include covered in
theorem piece_belongs (x : Copy B) (k : Fin 4)
    (h : hasPoint (pieceMask N B x.bits x.orig) k = true) :
    selected (reconstruct S (d (paint L S d cv B x)) x.orig) k = true := by
  by_cases hx : x.orig ∈ S
  · have eq := (copySlot_iff L B x k).mp h
    exact TIR3.ExactResidual.owns_local S d cv ⟨x.orig,hx⟩ _ k
      (by simp [paint,hx,eq])
  · have hn := fun i hi => hx ((covered x.orig).mpr ⟨i,hi⟩)
    have he := piece_star_at L B x hn
    rw [he,hasPoint_star] at h
    have H := (TIR3.PhysicalColours.owner_spec S d cv (.inr (Quot.mk _ ⟨x.orig,hx⟩))
      (paint L S d cv B x)).mpr (by simp [paint,hx])
    have eq : k = 3 := Fin.ext h
    subst k
    simpa [dataBit,reconstruct,hx,TIR2.CP07.V99.starMask,selected] using H

include hc covered joined card ho in
theorem selected_side (x : Copy B) (i : I) (hi : Endpoint M i x.orig) :
    ∃ p a b : Fin 3, (∀ j, colAt N x j ↔ j = p ∨ j = a) ∧
      Endpoint M i (other L x.orig p) ∧ ¬ Endpoint M i (other L x.orig a) ∧
      active (colour S d cv ⟨x.orig,(covered x.orig).mpr ⟨i,hi⟩⟩) a =
        {paint L S d cv B x} ∧ x.bits i = B.side i (other L x.orig a) := by
  classical
  obtain ⟨p,a,b,hpa,hpb,hab,hcol,hp,ha,hb,hmask⟩ := piece_corner_at L B x i hi
  change Endpoint M i (other L x.orig p) at hp
  change ¬ Endpoint M i (other L x.orig a) at ha
  change ¬ Endpoint M i (other L x.orig b) at hb
  have xS := (covered x.orig).mpr ⟨i,hi⟩
  let u : {x : V // x ∈ S} := ⟨x.orig,xS⟩
  have hAdj : (F).Adj x.orig (other L x.orig p) := by
    have ne := (other_spec L x.orig p).2
    rcases hi with h|h <;> rcases hp with k|k
    · exact (ne (k.trans h.symm)).elim
    · rw [k,h]; exact joined i
    · rw [k,h]; exact (joined i).symm
    · exact (ne (k.trans h.symm)).elim
  have kp : keep L q S d cv (L.port x.orig p) := by
    obtain ⟨j,hj,hjp⟩ := (physical_neighbor_iff L (keep L q S d cv) _ _).mp hAdj
    exact (other_injective L x.orig hjp) ▸ hj
  let v : {x : V // x ∈ S} := ⟨other L x.orig p,(J_adj_selected L q S d cv hAdj).2⟩
  have ep : (F).Adj u.val v.val := hAdj
  have du := (degree_of_pair L q S d cv ep (pair_fibre L q S d cv card ep)).1
  have localRule := degree_one_repeated_colour L q S d cv hc ho u p du kp
  have slot : b.castSucc = copySlot L B x :=
    (copySlot_iff L B x _).mp (by rw [hmask]; exact (hasPoint_corner b _).mpr rfl)
  have pal : colour S d cv u b.castSucc = paint L S d cv B x := by simp [paint,xS,slot,u]
  have side : x.bits i = B.side i (other L x.orig a) := by
    have ca := (hcol a).mpr (.inr rfl)
    exact ((goodAt_endpoint B x i hi (adjPort N x.orig a)).mp ca).resolve_left ha
  exact ⟨p,a,b,hcol,hp,ha,(localRule.2 a b hpa.symm hpb.symm hab).1.trans (congrArg singleton pal),side⟩

include hc covered joined card ho in
theorem ordinary_incidence (x : Copy B) (j : Fin 3) (hit : colAt N x j)
    (free : ∀ i, Endpoint M i x.orig → ¬ Endpoint M i (other L x.orig j)) (c : C) :
    L.port x.orig j ∈ localActive L (reconstruct S (d c)) x.orig ↔ c = paint L S d cv B x := by
  by_cases hx : x.orig ∈ S
  · obtain ⟨i,hi⟩ := (covered x.orig).mp hx
    obtain ⟨p,a,b,hcol,hp,_,hact,_⟩ := selected_side L q S d cv hc B covered joined card ho x i hi
    have eq : j = a := ((hcol j).mp hit).resolve_left (fun H => free i hi (H.symm ▸ hp))
    subst j
    exact (TIR3.PhysicalColours.active_on_edge L S d cv ⟨x.orig,(covered x.orig).mpr ⟨i,hi⟩⟩ a c).symm.trans
      (by rw [hact]; exact mem_singleton)
  · rw [mem_localActive_flag L,reconstruct,dif_neg hx,flagAt_starMask]
    exact (TIR3.PhysicalColours.owner_spec S d cv (.inr (Quot.mk _ ⟨x.orig,hx⟩)) c).trans
      (by simp [paint,hx,eq_comm])

include hc covered joined card ho in
theorem paint_pair (bc : Biconn (Adjacent G))
    (tree : (incidence (row (componentOf L q S d cv)
      (fun x => totalPal S d cv x.val))).IsTree)
    {x y : Copy B} (i : I) (hx : x.orig = M.left i) (hy : y.orig = M.right i)
    (bits : x.bits = y.bits) : paint L S d cv B x = paint L S d cv B y := by
  let u : {x : V // x ∈ S} := ⟨x.orig,(covered x.orig).mpr ⟨i,.inl hx⟩⟩
  let v : {x : V // x ∈ S} := ⟨y.orig,(covered y.orig).mpr ⟨i,.inr hy⟩⟩
  have ep : (F).Adj u.val v.val := by
    change (F).Adj x.orig y.orig
    rw [hx,hy]
    exact joined i
  obtain ⟨_,a,_,_,_,ha,hact,hA⟩ := selected_side L q S d cv hc B covered joined card ho x i (.inl hx)
  obtain ⟨_,b,_,_,_,hb,hbct,hB⟩ := selected_side L q S d cv hc B covered joined card ho y i (.inr hy)
  have ha' : paint L S d cv B x ∈ active (colour S d cv u) a := by
    change _ ∈ active (colour S d cv ⟨x.orig,_⟩) a
    rw [hact]; exact mem_singleton_self _
  have hb' : paint L S d cv B y ∈ active (colour S d cv v) b := by
    change _ ∈ active (colour S d cv ⟨y.orig,_⟩) b
    rw [hbct]; exact mem_singleton_self _
  exact TIR3.SeparatorSides.side_colours_agree L q S d cv hc bc M B i hx hy ep
    (pair_fibre L q S d cv card ep) tree ha hb (hA.symm.trans ((congrFun bits i).trans hB)) ha' hb'

include hc covered joined card ho in
theorem paint_core (bc : Biconn (Adjacent G))
    (tree : (incidence (row (componentOf L q S d cv)
      (fun x => totalPal S d cv x.val))).IsTree)
    {x y : Copy B} (he : core B x y) : paint L S d cv B x = paint L S d cv B y := by
  by_cases h : ∃ i : I, Ends (M := M) x.orig y.orig i
  · obtain ⟨i,H|H⟩ := h
    · exact paint_pair L q S d cv hc B covered joined card ho bc tree i H.1 H.2 he.2
    · exact (paint_pair L q S d cv hc B covered joined card ho bc tree i H.2 H.1 he.2.symm).symm
  · have ne := he.1.1
    have freed (i : I) (hx : Endpoint M i x.orig) (hy : Endpoint M i y.orig) : False := by
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact ne (hx.trans hy.symm)
      · exact h ⟨i,.inl ⟨hx,hy⟩⟩
      · exact h ⟨i,.inr ⟨hx,hy⟩⟩
      · exact ne (hx.trans hy.symm)
    obtain ⟨j,hj⟩ := ((fromLabelling L).adjNbr _ _).mp he.1
    obtain ⟨k,hk⟩ := ((fromLabelling L).adjNbr _ _).mp (netSym (G := G) he.1)
    have hj' : other L x.orig j = y.orig := hj
    have hk' : other L y.orig k = x.orig := hk
    have hx : colAt N x j := (goodAt_iff B x _).mpr ⟨y,hj.symm,he.2.symm⟩
    have hy : colAt N y k := (goodAt_iff B y _).mpr ⟨x,hk.symm,he.2⟩
    have Fx (i : I) (H : Endpoint M i x.orig) : ¬ Endpoint M i (other L x.orig j) := by
      rw [hj']; exact freed i H
    have Fy (i : I) (H : Endpoint M i y.orig) : ¬ Endpoint M i (other L y.orig k) := by
      rw [hk']; exact fun h => freed i h H
    have EX : G.ends (L.port x.orig j) = {x.orig,y.orig} := by rw [port_ends_exact,hj']
    have EY : G.ends (L.port y.orig k) = {x.orig,y.orig} := by rw [port_ends_exact,hk',pair_comm]
    have E := G.simple (EX.trans EY.symm)
    let c := paint L S d cv B x
    have A := (ordinary_incidence L q S d cv hc B covered joined card ho x j hx Fx c).mpr rfl
    have B' := (TIR3.PhysicalColours.coherent_data L S d hc c) (L.port x.orig j)
      x.orig (by simp [EX]) y.orig (by simp [EX])
    have Z := B'.mp A
    rw [E] at Z
    exact (ordinary_incidence L q S d cv hc B covered joined card ho y k hy Fy c).mp Z

include hc covered joined card ho in
theorem cell_monochrome [Fintype I] [DecidableEq I] (bc : Biconn (Adjacent G))
    (tree : (incidence (row (componentOf L q S d cv)
      (fun x => totalPal S d cv x.val))).IsTree)
    {s t : V} (hs : Adjacent G s t) (hopen : ∀ i : I, ¬ Ends (M := M) s t i)
    {x y : Copy B} (bits : x.bits = y.bits) : paint L S d cv B x = paint L S d cv B y := by
  have path := (opened_cell_iff B (netSym (G := G)) (netIrr (G := G)) (cubic_numbering N) bc hs hopen x y).mpr bits
  clear bits
  induction path with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (paint_core L q S d cv hc B covered joined card ho bc tree hab.1)

theorem piece_coherent [DecidableEq I] (x : Copy B) :
    coherent L (pieceMask N B x.bits) := by
  intro e u hu v hv
  by_cases ne : u = v
  · subst v; rfl
  · obtain ⟨j,hj⟩ := port_onto L u e ((mem_ports G u _).mpr hu)
    obtain ⟨k,hk⟩ := port_onto L v e ((mem_ports G v _).mpr hv)
    have hEnds := endpoints_eq ne hu hv
    have H₁ : other L u j = v :=
      fin_pair_other (other_spec L u j).2.symm ne ((port_ends_exact L u j).symm.trans (hj.symm ▸ hEnds))
    have H₂ : other L v k = u :=
      fin_pair_other (other_spec L v k).2.symm (Ne.symm ne)
        ((port_ends_exact L v k).symm.trans (hk.symm ▸ hEnds.trans (pair_comm _ _)))
    rw [← hj,mem_localActive_flag L]
    have right : L.port u j ∈ localActive L (pieceMask N B x.bits) v ↔
        flagAt (pieceMask N B x.bits v) k = true := hj ▸ (hk ▸ mem_localActive_flag L _ v k)
    rw [right,pieceMask_flag,pieceMask_flag]
    change (∃ a b : Copy B, a.orig = u ∧ b.orig = other L u j ∧ a.bits = x.bits ∧ b.bits = x.bits) ↔
      (∃ a b : Copy B, a.orig = v ∧ b.orig = other L v k ∧ a.bits = x.bits ∧ b.bits = x.bits)
    rw [H₁,H₂]
    exact ⟨fun ⟨a,b,ha,hb,hc,hd⟩ => ⟨b,a,hb,ha,hd,hc⟩,
      fun ⟨a,b,ha,hb,hc,hd⟩ => ⟨b,a,hb,ha,hd,hc⟩⟩

include hc covered joined card ho in
theorem piece_is_colour [Fintype I] [DecidableEq I] (bc : Biconn (Adjacent G))
    (tree : (incidence (row (componentOf L q S d cv)
      (fun x => totalPal S d cv x.val))).IsTree)
    {s t : V} (hs : Adjacent G s t) (hopen : ∀ i : I, ¬ Ends (M := M) s t i)
    (x : Copy B) : pieceMask N B x.bits = reconstruct S (d (paint L S d cv B x)) := by
  classical
  let c := paint L S d cv B x
  have sub : toPointSet (pieceMask N B x.bits) ⊆ toPointSet (reconstruct S (d c)) := by
    rintro ⟨v,j⟩ hp
    have hj := (mem_toPointSet _ _ _).mp hp
    by_cases H : ∃ y : Copy B, y.orig = v ∧ y.bits = x.bits
    · obtain ⟨y,rfl,hy⟩ := H
      have eq := cell_monochrome L q S d cv hc B covered joined card ho bc tree hs hopen hy
      rw [← hy] at hj
      have h := piece_belongs L S d cv B covered y j (by rw [hasPoint_selected]; exact hj)
      change paint L S d cv B y = c at eq
      rw [eq] at h
      exact (mem_toPointSet _ _ _).mpr h
    · rw [pieceMask_absent N x.bits v H,← hasPoint_selected,hasPoint_zero] at hj
      contradiction
  have nonzero : ∃ v, pieceMask N B x.bits v ≠ zeroMask := by
    refine ⟨x.orig,?_⟩
    intro hz
    have h := (copySlot_iff L B x (copySlot L B x)).mpr rfl
    rw [hz,hasPoint_zero] at h
    contradiction
  exact ((literalCircuit_iff_minimal L _).mp (hc c)).2.2 _ ((pointSet_subset ..).mp sub)
    (piece_coherent L B x) nonzero

end TIR3.CellPaint

#print axioms TIR3.CellPaint.piece_belongs
#print axioms TIR3.CellPaint.ordinary_incidence

#print axioms TIR3.CellPaint.cell_monochrome

#print axioms TIR3.CellPaint.piece_is_colour
