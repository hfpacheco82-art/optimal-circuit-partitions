import TIR3CircuitRegionStart
import TIR3ActiveSideObstruction
import M08V88GraphSplit

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.ActivePhysicalGraph

namespace TIR3.ActiveSides
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
set_option linter.unusedSectionVars false

theorem A_symm (L : Labelling G) (D : Finset (V × Fin 4)) : Symmetric (A L D) := by
  rintro u v ⟨f,hn,hf,hu,hv⟩
  exact ⟨f,hn.symm,hf.trans (Finset.pair_comm _ _),hv,hu⟩

theorem A_adj {L : Labelling G} {D : Finset (V × Fin 4)} {u v : V} (h : A L D u v) :
    Adjacent G u v := by
  obtain ⟨f,hn,hf,_,_⟩ := h
  exact ⟨hn,f,hf⟩

theorem incident_support (L : Labelling G) (D : Finset (V × Fin 4)) {x y : V}
    (h : A L D x y) : (atVertex D x).Nonempty := by
  classical
  obtain ⟨e,_,_,ha,_⟩ := h
  by_contra hn
  have H : (∑ p ∈ D, halfSig L x e p) = 0 := by
    change (∑ p ∈ D, if p.1 = x then signature L p e else 0) = 0
    rw [← Finset.sum_filter]
    change (∑ p ∈ atVertex D x, signature L p e) = 0
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
  unfold active at ha
  have z : (0 : ZMod 2) ≠ 1 := by decide
  simp [H,z] at ha

theorem same_activity (L : Labelling G) (D : Finset (V × Fin 4)) (e : E)
    (u v : V) (uv : u ≠ v) (he : G.ends e = {u,v})
    (closed : ∀ f, ∑ p ∈ D, signature L p f = 0) :
    active L u e D = active L v e D := by
  unfold active
  rw [TIR3.ExactLocalPieces.same_half L D u v e uv he (closed e)]

theorem second_neighbour (L : Labelling G) (D : Finset (V × Fin 4))
    (closed : ∀ f, ∑ p ∈ D, signature L p f = 0) (bc : Biconn (Adjacent G))
    {u v : V} (h : A L D u v) (one : (atVertex D u).card ≤ 1) :
    ∃ w, w ≠ v ∧ A L D u w := by
  classical
  have hc : (atVertex D u).card = 1 := by
    have H := Finset.card_pos.mpr (incident_support L D h)
    omega
  obtain ⟨f,uv,he,act0,_⟩ := h
  obtain ⟨ell,_,_,_,_⟩ := exists_bipolar_open_full uv he bc
  let D' := relabel L (toLabelling ell) D
  let k := maskSubset D' u
  have B : (∑ j : Fin 4, bit k j.val) = 1 := by
    rw [show (∑ j : Fin 4, bit k j.val) = (atVertex D' u).card from bits_card D' u,
      show D' = relabel L (toLabelling ell) D from rfl,reindex_local,relabel,Finset.card_map,hc]
  have two : ∀ m : Fin 16, (∑ j : Fin 4, bit m j.val) = 1 →
      ∃ j : Fin 3, j ≠ 0 ∧ flag m j = 1 := by decide
  obtain ⟨j,jn,hj⟩ := two k B
  obtain ⟨w,uw,ew⟩ := TIR3.NetworkLocalChart.port_ends ell u j
  have A1 : active L u (ell.edge u j).val D = 1 := by
    have HH := flag_active u f u v ell D' j
    rw [show maskSubset D' u = k from rfl,hj,active,
      show D' = relabel L (toLabelling ell) D from rfl,relabel_half] at HH
    simpa only [active,Nat.cast_one] using HH.symm
  have wv : w ≠ v := by
    intro eq
    rw [eq] at ew
    have ee := G.simple (ew.trans he.symm)
    apply jn
    exact (ell.edge u).injective (Subtype.ext (ee.trans ell.port_left.symm))
  exact ⟨w,wv,_,uw,ew,A1,(same_activity L D _ u w uw ew closed).symm.trans A1⟩

variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
noncomputable def reads (L : Labelling G) (D : Finset (V × Fin 4)) (i : J) (u : V) (b : Bool) : Prop :=
  ∃ w, ¬ Endpoint M i w ∧ S.side i w = b ∧ A L D u w

theorem not_endpoint_of_other {i : J} {u v w : V}
    (ends : Ends (M := M) u v i) (uw : Adjacent G u w) (wv : w ≠ v) :
    ¬ Endpoint M i w := by
  have wu : w ≠ u := uw.1.symm
  exact fun h => by rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact h.elim wu wv | exact h.elim wv wu

theorem equal_reads_on_pair (L : Labelling G) (D : Finset (V × Fin 4))
    (closed : ∀ f, ∑ p ∈ D, signature L p f = 0) (bc : Biconn (Adjacent G))
    (one : ∀ x, (atVertex D x).card ≤ 1)
    (conn : ∀ d, Conn (A L D) (fun x => (atVertex D x).Nonempty ∧ x ≠ d))
    {i : J} {u v : V} (ends : Ends (M := M) u v i) (h : A L D u v)
    (b : Bool) : reads M S L D i u b ↔ reads M S L D i v b := by
  classical
  have step {u v : V} (ends : Ends (M := M) u v i) (h : A L D u v) :
      reads M S L D i u b → reads M S L D i v b := by
    rintro ⟨a,an,ab,ua⟩
    by_contra nh
    obtain ⟨c,cu0,vc⟩ := second_neighbour L D closed bc (A_symm L D h) (one v)
    have rev : Ends (M := M) v u i := by
      rcases ends with ⟨x,y⟩|⟨x,y⟩
      · exact .inr ⟨y,x⟩
      · exact .inl ⟨y,x⟩
    have cn := not_endpoint_of_other M rev (A_adj vc) cu0
    let P (x : V) := (atVertex D x).Nonempty
    let Side (x : V) := ¬ Endpoint M i x ∧ S.side i x = b
    have at_u : Endpoint M i u := ends.elim (fun h => .inl h.1) (fun h => .inr h.1)
    have at_v : Endpoint M i v := ends.elim (fun h => .inr h.2) (fun h => .inl h.2)
    have au : a ≠ u := fun e => an (e.symm ▸ at_u)
    have cu : c ≠ u := fun e => cn (e.symm ▸ at_u)
    have cSide : ¬ Side c := fun hc => nh ⟨c,hc.1,hc.2,vc⟩
    exact TIR3.ActiveSideObstruction.cannot_cross (A L D) P Side u v a c (conn u)
      ⟨an,ab⟩ cSide (incident_support L D (A_symm L D ua))
      (incident_support L D (A_symm L D vc)) au cu (fun H => H.1 at_v)
      (fun x y xu yu xv yv act hx => by
        have ny : ¬ Endpoint M i y := by
          intro hh
          rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact hh.elim yu yv
          · exact hh.elim yv yu
        exact ⟨ny,(S.same i x y hx.1 ny (A_adj act)).symm.trans hx.2⟩)
      (fun x hx act => nh ⟨x,hx.1,hx.2,A_symm L D act⟩)
  refine ⟨step ends h,step ?_ (A_symm L D h)⟩
  exact ends.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)

end TIR3.ActiveSides

#print axioms TIR3.ActiveSides.equal_reads_on_pair
