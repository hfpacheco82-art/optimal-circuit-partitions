import TIR3PhysicalRegion
import TIR3UnitPorts

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge TIR2.CP07.V99
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.ActivePhysicalGraph TIR3.ActiveSides
open TIR3.RegionConnectivity TIR3.CellSelection

namespace TIR3.RegionReadout
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
variable (L : Labelling G) (D : Finset (V × Fin 4))
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

/-- A physical incidence is selected when both copies of a geometric edge
lie in one selected cell. This uses the literal physical edge identifier. -/
def regionFlag (R : Cells S → Prop) (u : V) (j : Fin 3) : Prop :=
  ∃ x y : Copy S, x.orig = u ∧ u ≠ y.orig ∧ G.ends (L.port u j) = {u,y.orig} ∧
    x.bits = y.bits ∧ R (cell M S x)

noncomputable def regionMask (R : Cells S → Prop) (u : V) : Mask := by
  classical
  exact buildMask (decide (regionFlag M S L R u 0)) (decide (regionFlag M S L R u 1))
    (decide (regionFlag M S L R u 2))

theorem active_flag (u : V) (j : Fin 3) :
    active L u (L.port u j) D = 1 ↔ flagAt (fromPointSet D u) j = true := by
  have E := halfAt_eq L u (L.port u j) (fromPointSet D)
  unfold halfAt at E
  rw [show toPointSet (fromPointSet D) = D from pointSetEquiv.right_inv _] at E
  simp only [mem_localActive_flag] at E
  classical
  rw [active,E]
  have z : (0 : ZMod 2) ≠ 1 := by decide
  have r : (0 : ℝ) ≠ 1 := by norm_num
  by_cases h : flagAt (fromPointSet D u) j = true <;> simp [h,z,r]

theorem flag_readout
    (closed : ∀ f, ∑ p ∈ D, signature L p f = 0) (bc : Biconn (Adjacent G))
    (one : ∀ u, (atVertex D u).card ≤ 1)
    (conn : ∀ d, Conn (A L D) (fun x => (atVertex D x).Nonempty ∧ x ≠ d))
    (star : ∀ u, (∀ i, ¬ Endpoint M i u) → (atVertex D u).Nonempty →
      ∀ v, Adjacent G u v → A L D u v)
    (pair : ∀ i u v, Ends (M := M) u v i → (atVertex D u).Nonempty → A L D u v)
    (whole : ∀ x y : Copy S, x.bits = y.bits → (chosen M S L D x ↔ chosen M S L D y))
    (u : V) (j : Fin 3) :
    regionFlag M S L (region M S L D) u j ↔ active L u (L.port u j) D = 1 := by
  classical
  constructor
  · rintro ⟨x,y,hx,uv,he,eq,z,ze,hz⟩
    have H : chosen M S L D x := (whole z x (congrArg Subtype.val ze)).mp hz
    have adj : Adjacent G u y.orig := ⟨uv,L.port u j,he⟩
    have corexy : core S x y := ⟨hx.symm ▸ adj,eq⟩
    have act : A L D x.orig y.orig := by
      by_cases hp : ∃ i, Ends (M := M) x.orig y.orig i
      · obtain ⟨i,hi⟩ := hp
        exact pair i _ _ hi H.1
      · exact (ordinary M S L D x y corexy (fun i hi => hp ⟨i,hi⟩) star).mp H
    obtain ⟨f,_,ef,haf,_⟩ := act
    have hf := G.simple ((hx ▸ ef : G.ends f = {u,y.orig}).trans he.symm)
    rw [hf,hx] at haf
    exact haf
  · intro act
    let e := L.port u j
    have hu : u ∈ G.ends e := (mem_ports G u e).mp (by
      rw [← L.onboard]; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    have hc := Finset.card_erase_of_mem hu
    rw [G.loopless] at hc
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < ((G.ends e).erase u).card)
    obtain ⟨vu,hv⟩ := Finset.mem_erase.mp hv
    have uv := vu.symm
    have he : G.ends e = {u,v} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩
      · simp [G.loopless,uv]
    have a : A L D u v := ⟨e,uv,he,act,(same_activity L D e u v uv he closed).symm.trans act⟩
    obtain ⟨x,y,hx,hy,eq,Hx,_⟩ := selected_edge_lift M S L D closed bc one conn star a
    exact ⟨x,y,hx,hy.symm ▸ uv,hy.symm ▸ he,eq,x,rfl,Hx⟩

private theorem unit_build : ∀ m : Mask,
    (∀ a b : Fin 4, selected m a = true → selected m b = true → a = b) →
    buildMask (flagAt m 0) (flagAt m 1) (flagAt m 2) = m := by decide

theorem mask_eq_from_flags (R : Cells S → Prop)
    (one : ∀ u, (atVertex D u).card ≤ 1)
    (flag : ∀ u j, regionFlag M S L R u j ↔ active L u (L.port u j) D = 1) :
    toPointSet (regionMask M S L R) = D := by
  classical
  have eq (u : V) : regionMask M S L R u = fromPointSet D u := by
    have flag_eq (j : Fin 3) :
        decide (regionFlag M S L R u j) = flagAt (fromPointSet D u) j :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact (flag u j).trans (active_flag L D u j))
    rw [regionMask,flag_eq 0,flag_eq 1,flag_eq 2]
    apply unit_build
    intro a b ha hb
    have A : (u,a) ∈ atVertex D u := by
      rw [selected_fromPointSet,decide_eq_true_eq] at ha
      simp [atVertex,ha]
    have B : (u,b) ∈ atVertex D u := by
      rw [selected_fromPointSet,decide_eq_true_eq] at hb
      simp [atVertex,hb]
    have c := Finset.card_pos.mpr ⟨_,A⟩
    have O := one u
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (by omega : (atVertex D u).card = 1)
    rw [hp,Finset.mem_singleton] at A B
    exact congrArg Prod.snd (A.trans B.symm)
  rw [show regionMask M S L R = fromPointSet D from funext eq]
  exact pointSetEquiv.right_inv _

end TIR3.RegionReadout

#print axioms TIR3.RegionReadout.flag_readout
#print axioms TIR3.RegionReadout.mask_eq_from_flags
