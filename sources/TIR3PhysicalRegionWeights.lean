import TIR3RegionFamily

open scoped BigOperators Classical
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced TIR3.DoubleCharge
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.RegionConnectivity TIR3.RegionReadout
open TIR3.LocalRegionWeights

namespace TIR3.PhysicalRegionWeights
variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] [DecidableEq J] {G : Network V E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

open TIR3.RegionWeightBinding TIR3.RegionFamily

theorem weights (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q : E) (s t : V) (st : s ≠ t)
    (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (hcir : ∀ i, _root_.M08.V85.Circuit (openSig L q) (C i))
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s q = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1)
    (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (R : I → Cells S → Prop) (hR : ∀ i, 0 < z i → Good M S L (C i) (R i)) :
    (∀ c : Cells S, (∑ i, if R i c then z i else 0) = 1) ∧
    (∀ (a : J) (f : E), G.ends f = {M.left a,M.right a} → ∀ b : Bool,
      (∑ i, if R i (bridgeVertex S a b) ∧ ¬ R i (bridgeVertex S a (!b)) then z i else 0) =
        (mass L C z (M.left a) f - 1) / 2) := by
  classical
  have hne (i : I) := (hcir i).1
  have hopen (i : I) := (hcir i).2.1
  have chart (u : V) := TIR3.NetworkLocalChart.network_chart L C z q s t st hq bc hne
    hopen hbal hz hcov hodd htight opt u
  have tight := TIR3.GlobalTightness.all_noneligible_tight L C z q s t st hq bc hne
    hopen hbal hz hcov hodd htight opt
  obtain ⟨aux,_,_,_,_⟩ := exists_bipolar_open_full st hq bc
  have cub := cubic_numbering (numbering aux)
  have both (a : J) (f : E) (hf : G.ends f = {M.left a,M.right a}) (b : Bool) :
      (∑ i, if R i (bridgeVertex S a b) then z i else 0) = 1 ∧
      (∑ i, if R i (bridgeVertex S a b) ∧ ¬ R i (bridgeVertex S a (!b)) then z i else 0) =
          (mass L C z (M.left a) f - 1) / 2 := by
    let u := M.left a
    have hu : Endpoint M a u := .inl rfl
    obtain ⟨v,⟨hv,⟨uv,g,hg⟩,bv⟩,_⟩ := S.port a u hu b
    obtain ⟨v',⟨hv',⟨uv',g',hg'⟩,bv'⟩,_⟩ := S.port a u hu (!b)
    have hneB : b ≠ !b := by cases b <;> decide
    have vd : v ≠ v' := fun eq => hneB (bv.symm.trans (eq ▸ bv'))
    obtain ⟨e,w,ell,t0,maj,full,left,right⟩ := chart u
    have locate (g : E) (v : V) (h : G.ends g = {u,v}) :
        ∃ j : Fin 3, (ell.edge u j).val = g := by
      obtain ⟨j,hj⟩ := (ell.edge u).surjective ⟨g,(mem_ports G u g).mpr (by simp [h])⟩
      exact ⟨j,congrArg Subtype.val hj⟩
    obtain ⟨p,hp⟩ := locate f (M.right a) hf
    obtain ⟨j,hj⟩ := locate g v hg
    obtain ⟨l,hl⟩ := locate g' v' hg'
    have g_eq (k l : Fin 3) (v w : V) (hv : u ≠ v) (hw : u ≠ w)
        (h : G.ends (ell.edge u k).val = {u,v}) (h' : G.ends (ell.edge u l).val = {u,w})
        (eq : k = l) : v = w := by
      have T : v ∈ G.ends (ell.edge u l).val := by rw [← eq,h]; simp
      rw [h'] at T
      exact (show v = u ∨ v = w by simpa using T).resolve_left hv.symm
    have right_ne : u ≠ M.right a := (M.edge a).1.1
    have jp : j ≠ p := fun eq => hv (.inr (g_eq j p v _ uv right_ne (hj.symm ▸ hg) (hp.symm ▸ hf) eq))
    have lp : l ≠ p := fun eq => hv' (.inr (g_eq l p v' _ uv' right_ne (hl.symm ▸ hg') (hp.symm ▸ hf) eq))
    have jl : j ≠ l := fun eq => vd (g_eq j l v v' uv uv' (hj.symm ▸ hg) (hl.symm ▸ hg') eq)
    have ext (k : Fin 3) (kp : k ≠ p) : mass L C z u (ell.edge u k).val = 1 := by
      obtain ⟨w,uw,hw⟩ := TIR3.NetworkLocalChart.port_ends ell u k
      apply tight _ u w hw
      right
      intro hw'
      have ew := split_edge_matching (Adjacent G) (netSym (G := G)) (netIrr (G := G)) cub bc
        hw' (M.edge a)
      have H := G.simple ((ew ▸ hw : G.ends (ell.edge u k).val = {u,M.right a}).trans hf.symm)
      exact kp ((ell.edge u).injective (Subtype.ext (H.trans hp.symm)))
    have rd (b' : Bool) (k : Fin 3) (g' : E) (v' : V) (uv' : u ≠ v')
        (hv' : ¬ Endpoint M a v') (bv' : S.side a v' = b')
        (hg' : G.ends g' = {u,v'}) (hk : (ell.edge u k).val = g')
        (o : Fin 3) (ho : L.port u o = (ell.edge u k).val) (Q : Cells S → Prop) :
        regionFlag M S L Q u o ↔ Q (bridgeVertex S a b') := by
      simpa only [bridgeCopy_orig, bridgeCopy_bit] using
        TIR3.ExteriorRead.split M S L (bridgeCopy S a b') v' o a
          (by simpa only [bridgeCopy_orig] using uv')
          (by change G.ends (L.port u o) = {u,v'}; rw [ho,hk]; exact hg')
          (by simpa only [bridgeCopy_orig] using hu) hv'
          (by simpa only [bridgeCopy_bit] using bv') Q
    have H := oriented _ z _ hz t0 maj full left right p j l jp lp jl ext
    have B := bind_at_ports M S L C z hz R hR ell j l _ _
      (rd b j g v uv hv bv hg hj) (rd (!b) l g' v' uv' hv' bv' hg' hl)
    exact ⟨B.1.symm.trans H.1,B.2.symm.trans (by simpa only [hp] using H.2.1)⟩
  refine ⟨?_,fun a f hf b => (both a f hf b).2⟩
  intro c
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp c.property
  have eq : cell M S x = c := Subtype.ext hx
  rw [← eq]
  by_cases paired : ∃ a, Endpoint M a x.orig
  · obtain ⟨a,ha⟩ := paired
    obtain ⟨y,hy,hxy⟩ := left_copy M S x ha
    have eqy : y = bridgeCopy S a (y.bits a) := (bridgeCopy_unique S a hy).symm
    have cell_eq : cell M S x = bridgeVertex S a (y.bits a) :=
      Subtype.ext (hxy.symm.trans (congrArg (fun w : Copy S => w.bits) eqy))
    obtain ⟨_,f,hf⟩ := (M.edge a).1
    rw [cell_eq]
    exact (both a f hf (y.bits a)).1
  · let u := x.orig
    obtain ⟨e,w,ell,_,_,full,_,_⟩ := chart u
    have ext (k : Fin 3) : mass L C z u (ell.edge u k).val = 1 := by
      obtain ⟨w,uw,hw⟩ := TIR3.NetworkLocalChart.port_ends ell u k
      apply tight _ u w hw
      by_cases h : (ell.edge u k).val = q
      · exact .inl h
      · exact .inr (fun sep => paired (complete _ _ _ hw h sep))
    obtain ⟨b7,b8,hs⟩ := full ⟨ext 1,ext 2⟩
    obtain ⟨v,uv,hv⟩ := TIR3.NetworkLocalChart.port_ends ell u 0
    have rd (a : Fin 3) (ha : L.port u a = (ell.edge u 0).val) (Q : Cells S → Prop) :
        regionFlag M S L Q u a ↔ Q (cell M S x) :=
      TIR3.ExteriorRead.unsplit M S L x v a uv (ha.symm ▸ hv) (fun i hi => paired ⟨i,hi⟩) Q
    exact (bind_at_ports M S L C z hz R hR ell 0 0 _ _ rd rd).1.symm.trans
      (unit_at_full _ z hz b8 hs 0)

theorem network_weights (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q : E) (s t : V) (st : s ≠ t)
    (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (hcir : ∀ i, _root_.M08.V85.Circuit (openSig L q) (C i))
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s q = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1)
    (M : SplitSpec (I := J) (Adjacent G)) (S : SideLabels M)
    (complete : ∀ (u v : V) (f : E), G.ends f = {u,v} → f ≠ q → SplitEdge (Adjacent G) u v →
      ∃ j, Endpoint M j u)
    (ho : ∀ i, ¬ Ends (M := M) s t i) :
    ∃ R : I → Cells S → Prop, (∀ i, 0 < z i → Good M S L (C i) (R i)) ∧
      (∀ c : Cells S, (∑ i, if R i c then z i else 0) = 1) ∧
      (∀ (a : J) (f : E), G.ends f = {M.left a,M.right a} → ∀ b : Bool,
        (∑ i, if R i (bridgeVertex S a b) ∧ ¬ R i (bridgeVertex S a (!b)) then z i else 0) =
          (mass L C z (M.left a) f - 1) / 2) := by
  obtain ⟨R,hR⟩ := exists_family L C z q s t st hq bc hcir hbal hz hcov hodd
    htight opt M S complete ho
  exact ⟨R,hR,weights L C z q s t st hq bc hcir hbal hz hcov hodd htight opt M S complete R hR⟩

end TIR3.PhysicalRegionWeights

#print axioms TIR3.PhysicalRegionWeights.weights

#print axioms TIR3.PhysicalRegionWeights.network_weights
