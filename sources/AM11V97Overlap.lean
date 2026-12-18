import M08V88BuildRows
import M08V88BuildPrice
import CP07V97Incidence

namespace TIR2.AM11.V97
open TIR2.V88.Separators TIR2.V57.Geometry TIR2.Amigo05.V70
open TIR2.CP07.V96
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} (L : SideLabels M)
variable (N : Numbering (adj := adj))

abbrev Marked (M : SplitSpec (I := I) adj) := {v : V // ∃ i, Endpoint M i v}
abbrev Right (L : SideLabels M) := PieceIndex L ⊕ I
abbrev Nodes (L : SideLabels M) := Option (Marked M) ⊕ Right L
abbrev Retained (M : SplitSpec (I := I) adj) :=
  {p : V × Fin 4 // p.2.val = 3 ∨ ∃ i, Endpoint M i p.1}

local instance : Fintype (Retained M) := Fintype.ofFinite _

def rightIndex : Right L → AllIndex L
  | .inl b => .inl b
  | .inr i => .inr (.inl i)

theorem rightIndex_injective : Function.Injective (rightIndex L) := by
  rintro (a|a) (b|b) h <;> simp_all [rightIndex]

noncomputable def leftOwner (p : Retained M) : Option (Marked M) := by
  classical
  exact if h : p.val.2.val = 3 then none else
    some ⟨p.val.1,p.property.resolve_left h⟩

theorem rightCover (sym : Symmetric adj) (irrefl : Irreflexive adj) (p : Retained M) :
    ∃! c : Right L, hasPoint (allColumn N sym (rightIndex L c) p.val.1) p.val.2 = true := by
  obtain ⟨c,hc,hu⟩ := allColumn_cover (L := L) N sym irrefl p.val.1 p.val.2
  rcases c with b|i|t
  · exact ⟨.inl b,hc,fun c h => rightIndex_injective L (hu _ h)⟩
  · exact ⟨.inr i,hc,fun c h => rightIndex_injective L (hu _ h)⟩
  · change hasPoint (TMask t.val p.val.1) p.val.2 = true at hc
    by_cases h : p.val.1 = t.val
    · have hnot : p.val.2.val ≠ 3 := by simpa [TMask,h] using hc
      obtain ⟨i,hi⟩ := p.property.resolve_left hnot
      exact (t.property i (h ▸ hi)).elim
    · simp [TMask,h] at hc

noncomputable def rightOwner (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (p : Retained M) : Right L := Classical.choose (rightCover L N sym irrefl p)

theorem rightOwner_iff (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (p : Retained M) (c : Right L) :
    rightOwner L N sym irrefl p = c ↔
      hasPoint (allColumn N sym (rightIndex L c) p.val.1) p.val.2 = true := by
  have H := Classical.choose_spec (rightCover L N sym irrefl p)
  exact ⟨fun h => h ▸ H.1,fun h => (H.2 c h).symm⟩

def lft (p : Retained M) : Nodes L := .inl (leftOwner p)

def rgt (sym : Symmetric adj) (irrefl : Irreflexive adj) (p : Retained M) : Nodes L :=
  .inr (rightOwner L N sym irrefl p)

theorem residual_root (sym : Symmetric adj) (irr : Irreflexive adj) (i : I) :
    component (lft L) (rgt L N sym irr) (.inr (.inr i)) =
      component (lft L) (rgt L N sym irr) (.inl none) := by
  let p : Retained M := ⟨(M.left i,3),Or.inl rfl⟩
  have H₁ : leftOwner p = none := by simp [leftOwner,p,show (3 : Fin 4).val = 3 from rfl]
  have H₂ := (rightOwner_iff L N sym irr p (.inr i)).mpr (by
    change hasPoint (DMask N sym i (M.left i)) 3 = true
    rw [DMask_here N sym i (M.left i) (.inl rfl),hasPoint_dlocal]
    exact .inr rfl)
  simpa only [lft,rgt,H₁,H₂] using (component_edge (lft L) (rgt L N sym irr) p).symm

theorem marked_root (sym : Symmetric adj) (irr : Irreflexive adj) (v : Marked M) :
    component (lft L) (rgt L N sym irr) (.inl (some v)) =
      component (lft L) (rgt L N sym irr) (.inl none) := by
  obtain ⟨i,hi⟩ := v.property
  let k := spliceIdx N sym i v.val hi
  let p : Retained M := ⟨(v.val,k.castSucc),Or.inr v.property⟩
  have hn : k.val ≠ 3 := by omega
  have H₁ : leftOwner p = some v := by
    simp [leftOwner,p,Fin.coe_castSucc,hn]
  have H₂ := (rightOwner_iff L N sym irr p (.inr i)).mpr (by
    change hasPoint (DMask N sym i v.val) k.castSucc = true
    rw [DMask_here N sym i _ hi,hasPoint_dlocal]
    exact .inl rfl)
  have he := component_edge (lft L) (rgt L N sym irr) p
  simp only [lft,rgt,H₁,H₂] at he
  exact he.trans (residual_root L N sym irr i)

theorem piece_touch [Nonempty I] (L : SideLabels M)
    (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (b : PieceIndex L) :
    ∃ (i : I) (v : V) (hv : Endpoint M i v) (bit : Bool),
      (endpointCopy L i v hv bit).bits = b.val := by
  obtain ⟨x,hx⟩ := seenVec_exists b
  let j : I := Classical.choice inferInstance
  let P (c : I → Bool) : Prop := ∃ (i : I) (v : V) (hv : Endpoint M i v) (bit : Bool),
    (endpointCopy L i v hv bit).bits = c
  have ini : P (bridgeCopy L j false).bits := by
    let y := bridgeCopy L j false
    have H := endpointCopy_unique (L := L) j (v := M.left j) (Or.inl rfl) (x := y) rfl
    exact ⟨j,M.left j,.inl rfl,y.bits j,congrArg Copy.bits H⟩
  have transfer {b c : I → Bool}
      (h : Relation.ReflTransGen (fun u v => ∃ i, quotientAdj L i u v) b c)
      (hb : P b) : P c := by
    induction h with
    | refl => exact hb
    | tail _ he _ =>
      obtain ⟨i,y,z,_,hz,ha⟩ := he
      have hh := endpointCopy_unique (L := L) i (v := M.left i) (.inl rfl) (x := z) ha.2.1
      exact ⟨i,M.left i,.inl rfl,z.bits i,(congrArg Copy.bits hh).trans hz⟩
  rw [← hx]
  exact transfer (quotient_connected L
    (enlarge_connected_of_open L sym irr cub bc hs hopen (bridgeCopy L j false) x)) ini

theorem piece_root [Nonempty I] (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (b : PieceIndex L) :
    component (lft L) (rgt L N sym irr) (.inr (.inl b)) =
      component (lft L) (rgt L N sym irr) (.inl none) := by
  obtain ⟨i,v,hv,bit,hb⟩ := piece_touch L sym irr cub bc hs hopen b
  obtain ⟨a,c,_,_,_,ha,hc⟩ := piece_corner_pair (L := L) N sym irr i v hv
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, pieceMask N L b.val v = corner k := by
    rw [← hb]
    cases bit
    · exact ⟨a,ha⟩
    · exact ⟨c,hc⟩
  let p : Retained M := ⟨(v,k.castSucc),Or.inr ⟨i,hv⟩⟩
  have hn : k.val ≠ 3 := by omega
  have H₁ : leftOwner p = some (⟨v,⟨i,hv⟩⟩ : Marked M) := by
    simp [leftOwner,p,Fin.coe_castSucc,hn]
  have H₂ := (rightOwner_iff L N sym irr p (.inl b)).mpr (by
    change hasPoint (pieceMask N L b.val v) k.castSucc = true
    rw [hk,hasPoint_corner]
    rfl)
  have he := (component_edge (lft L) (rgt L N sym irr) p).symm
  simp only [lft,rgt,H₁,H₂] at he
  exact he.trans (marked_root L N sym irr ⟨v,⟨i,hv⟩⟩)

theorem retained_overlap_connected [Nonempty I] (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i)
    (u v : Nodes L) :
    component (lft L) (rgt L N sym irr) u = component (lft L) (rgt L N sym irr) v := by
  have H (w : Nodes L) : component (lft L) (rgt L N sym irr) w =
      component (lft L) (rgt L N sym irr) (.inl none) := by
    rcases w with (_|a)|(b|i)
    · rfl
    · exact marked_root L N sym irr a
    · exact piece_root L N sym irr cub bc hs hopen b
    · exact residual_root L N sym irr i
  exact (H u).trans (H v).symm

#print axioms retained_overlap_connected
end
end TIR2.AM11.V97
