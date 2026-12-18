import TIR3CellActivation

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.ActivePhysicalGraph TIR3.ActiveSides
open TIR3.CellSelection

namespace TIR3.RegionConnectivity
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Network V E}
variable (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
variable (L : Labelling G) (D : Finset (V × Fin 4))
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
local notation "Reach" => Relation.ReflTransGen

def cell (x : Copy S) : Cells S := ⟨x.bits,bits_mem_cells S x⟩
def region (c : Cells S) : Prop := ∃ x : Copy S, cell M S x = c ∧ chosen M S L D x

theorem pair_copies {i : J} {u v : V} (h : Ends (M := M) u v i) (b : Bool) :
    ∃ x y : Copy S, x.orig = u ∧ y.orig = v ∧ x.bits = y.bits ∧ x.bits i = b := by
  classical
  have U : Endpoint M i u := h.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have V' : Endpoint M i v := h.elim (fun h => .inr h.2) (fun h => .inl h.2)
  have ad : Adjacent G u v := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (M.edge i).1
    · exact adjacent_symm G (M.edge i).1
  let k := Function.update (S.side · u) i b
  let x : Copy S := copyAt S u k (fun j hj => by
    have ij : j ≠ i := fun e => hj (e.symm ▸ U)
    simp [k,ij])
  let y : Copy S := copyAt S v k (fun j hj => by
    have ij : j ≠ i := fun e => hj (e.symm ▸ V')
    have uh : ¬ Endpoint M j u := fun h' => ij (M.disjoint j i u h' U)
    simpa [k,ij] using S.same j u v uh hj ad)
  exact ⟨x,y,rfl,rfl,rfl,by simp [x,copyAt,k]⟩

theorem left_copy {i : J} (x : Copy S) (hx : Endpoint M i x.orig) :
    ∃ y : Copy S, y.orig = M.left i ∧ y.bits = x.bits := by
  rcases hx with hl|hr
  · exact ⟨x,hl,rfl⟩
  · let y := copyAt S (M.left i) x.bits (by
      intro j hj
      have ne : j ≠ i := fun e => hj (.inl (congrArg M.left e.symm))
      have hxj : ¬ Endpoint M j x.orig := fun h => ne (M.disjoint j i x.orig h (.inr hr))
      exact (x.fixed j hxj).trans (S.same j _ _ hxj hj (hr ▸ adjacent_symm G (M.edge i).1)))
    exact ⟨y,rfl,rfl⟩

theorem fibre_step (x y : Copy S) (hxy : x.orig = y.orig)
    (hx : chosen M S L D x) (hy : chosen M S L D y) :
    Reach (Link (cellGraph S).Adj (region M S L D)) (cell M S x) (cell M S y) := by
  classical
  by_cases hb : x.bits = y.bits
  · have eq := Copy.ext' S hxy hb
    subst y
    exact .refl
  · have H : ∃ i, x.bits i ≠ y.bits i := by
      apply Classical.byContradiction; intro hn
      apply hb
      funext i
      apply Classical.byContradiction; intro h
      exact hn ⟨i,h⟩
    obtain ⟨i,hi⟩ := H
    have hX : Endpoint M i x.orig := by
      apply Classical.byContradiction; intro hn
      have hn' : ¬ Endpoint M i y.orig := hxy ▸ hn
      exact hi (by rw [x.fixed i hn,y.fixed i hn',hxy])
    have hY : Endpoint M i y.orig := hxy ▸ hX
    obtain ⟨a,ha,ab⟩ := left_copy M S x hX
    obtain ⟨b,hb',bb⟩ := left_copy M S y hY
    exact .single ⟨⟨x,rfl,hx⟩,⟨y,rfl,hy⟩,i,a,b,ab,bb,ha,hb',
      fun h => hi ((congrFun ab i).symm.trans (h.trans (congrFun bb i)))⟩

theorem selected_edge_lift
    (closed : ∀ f, ∑ p ∈ D, signature L p f = 0) (bc : Biconn (Adjacent G))
    (one : ∀ u, (atVertex D u).card ≤ 1)
    (conn : ∀ d, Conn (A L D) (fun x => (atVertex D x).Nonempty ∧ x ≠ d))
    (star : ∀ u, (∀ i, ¬ Endpoint M i u) → (atVertex D u).Nonempty →
      ∀ v, Adjacent G u v → A L D u v)
    {u v : V} (h : A L D u v) :
    ∃ x y : Copy S, x.orig = u ∧ y.orig = v ∧ x.bits = y.bits ∧
      chosen M S L D x ∧ chosen M S L D y := by
  classical
  by_cases hp : ∃ i, Ends (M := M) u v i
  · obtain ⟨i,he⟩ := hp
    obtain ⟨w,wv,uw⟩ := second_neighbour L D closed bc h (one u)
    let b := S.side i w
    have hR : reads M S L D i u b := ⟨w,not_endpoint_of_other M he (A_adj uw) wv,rfl,uw⟩
    have hR' := (equal_reads_on_pair M S L D closed bc one conn he h b).mp hR
    obtain ⟨x,y,hx,hy,eq,bit⟩ := pair_copies M S he b
    have U : Endpoint M i u := he.elim (fun e => .inl e.1) (fun e => .inr e.1)
    have W : Endpoint M i v := he.elim (fun e => .inr e.2) (fun e => .inl e.2)
    refine ⟨x,y,hx,hy,eq,chosen_of_read M S L D (hx.symm ▸ U) ?_,
      chosen_of_read M S L D (hy.symm ▸ W) ?_⟩
    · rw [hx,bit]; exact hR
    · rw [hy,← eq,bit]; exact hR'
  · obtain ⟨x,y,hx,hy,hC⟩ := liftedEdge S (netSym (G := G)) (A_adj h)
    have hOrd (i : J) : ¬ Ends (M := M) x.orig y.orig i := by
      rw [hx,hy]; exact fun a => hp ⟨i,a⟩
    have hOrd' (i : J) : ¬ Ends (M := M) y.orig x.orig i := fun he => hOrd i (rev_ends M he)
    have C' : core S y x := ⟨adjacent_symm G hC.1,hC.2.symm⟩
    exact ⟨x,y,hx,hy,hC.2,(ordinary M S L D x y hC hOrd star).mpr (hx.symm ▸ hy.symm ▸ h),
      (ordinary M S L D y x C' hOrd' star).mpr (hy.symm ▸ hx.symm ▸ A_symm L D h)⟩

theorem forgetLink {K : V → Prop} {u v : V} (h : Reach (Link (A L D) K) u v) :
    Reach (A L D) u v := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.2.2

theorem selected_cells_connected
    (closed : ∀ f, ∑ p ∈ D, signature L p f = 0) (bc : Biconn (Adjacent G))
    (cub : Cubic (Adjacent G)) (one : ∀ u, (atVertex D u).card ≤ 1)
    (conn : ∀ d, Conn (A L D) (fun x => (atVertex D x).Nonempty ∧ x ≠ d))
    (star : ∀ u, (∀ i, ¬ Endpoint M i u) → (atVertex D u).Nonempty →
      ∀ v, Adjacent G u v → A L D u v) :
    Conn (cellGraph S).Adj (region M S L D) := by
  classical
  intro c d hc hd
  obtain ⟨x,rfl,hx⟩ := hc
  obtain ⟨y,rfl,hy⟩ := hd
  have P {u v : V} (hu : (atVertex D u).Nonempty) (hv : (atVertex D v).Nonempty) : Reach (A L D) u v := by
    by_cases h : u = v
    · subst v; exact .refl
    · obtain ⟨a,b,c,ab,_,_,HA⟩ := cub u
      have au := ((HA a).mpr (.inl rfl)).1.symm
      have bu := ((HA b).mpr (.inr (.inl rfl))).1.symm
      by_cases av : a = v
      · exact forgetLink L D (conn b u v ⟨hu,bu.symm⟩ ⟨hv,by rw [← av]; exact ab⟩)
      · exact forgetLink L D (conn a u v ⟨hu,au.symm⟩ ⟨hv,Ne.symm av⟩)
  have lift {u v : V} (h : Reach (A L D) u v) :
      ∀ a b : Copy S, a.orig = u → b.orig = v →
        chosen M S L D a → chosen M S L D b →
        Reach (Link (cellGraph S).Adj (region M S L D)) (cell M S a) (cell M S b) := by
    induction h with
    | refl => exact fun a b ha hb h1 h2 => fibre_step M S L D a b (ha.trans hb.symm) h1 h2
    | tail _ h ih =>
      intro a b ha hb h1 h2
      obtain ⟨p,q,hp,hq,eq,hP,hQ⟩ := selected_edge_lift M S L D closed bc one conn star h
      have H := ih a p ha hp h1 hP
      have same : cell M S p = cell M S q := Subtype.ext eq
      rw [same] at H
      exact H.trans (fibre_step M S L D q b (hq.trans hb.symm) hQ h2)
  exact lift (P hx.1 hy.1) x y rfl rfl hx hy

end TIR3.RegionConnectivity

#print axioms TIR3.RegionConnectivity.selected_cells_connected
