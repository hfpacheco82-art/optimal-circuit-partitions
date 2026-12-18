import AM13Colour
import AM13Kernel

open Finset
open TIR2.Amigo05.V70
open TIR2.AM13.Kernel TIR2.AM13.Colour
namespace TIR2.AM13.AbstractColour
noncomputable section
set_option linter.unusedSectionVars false

structure Geometry {I X : Type} (M : Model (Fin 3) I X) where
  ends : I → Finset (Fin 3)
  internal_size : ∀ i, (ends i).card = 2
  simple : Function.Injective ends
  noRepeatedInternal : ∀ v j k i, M.port v j = .inl i → M.port v k = .inl i → j = k
  internalSeen : ∀ {i v}, v ∈ ends i ↔ ∃ j, M.port v j = .inl i
  exteriorSeen : ∀ x : X, ∃ v w : Fin 3, ∃ j k : Fin 3,
    v ≠ w ∧ M.port v j = .inr x ∧ M.port w k = .inr x

variable {I X : Type}
variable {M : Model (Fin 3) I X}

theorem internal_other (G : Geometry M) {v j : Fin 3} {i : I} (h : M.port v j = .inl i) :
    ∃ w k : Fin 3, w ≠ v ∧ M.port w k = .inl i := by
  have hv := G.internalSeen.mpr ⟨j,h⟩
  have hcard : ((G.ends i).erase v).card = 1 := by rw [card_erase_of_mem hv,G.internal_size]
  obtain ⟨w,hw⟩ := card_pos.mp (hcard ▸ (by decide : 0 < 1))
  obtain ⟨k,hk⟩ := G.internalSeen.mp (mem_erase.mp hw).2
  exact ⟨w,k,(mem_erase.mp hw).1,hk⟩

theorem exterior_port (G : Geometry M) (v : Fin 3) : ∃ j x, M.port v j = .inr x := by
  classical
  by_contra! h
  have H (j : Fin 3) : ∃ i : I, M.port v j = .inl i := by
    cases e : M.port v j with
    | inl i => exact ⟨i,rfl⟩
    | inr x => exact (h j x e).elim
  choose i hi using H
  have K (j : Fin 3) := internal_other G (hi j)
  choose w k hw hk using K
  have E (j : Fin 3) : G.ends (i j) = {v,w j} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨G.internalSeen.mpr ⟨j,hi j⟩,
        singleton_subset_iff.mpr (G.internalSeen.mpr ⟨k j,hk j⟩)⟩
    · rw [G.internal_size]
      simp [(hw j).symm]
  have hwInj : Function.Injective w := by
    intro a b hab
    have hh := G.simple ((E a).trans (hab ▸ (E b).symm))
    exact G.noRepeatedInternal _ _ _ (i a) (hi a) (hh.symm ▸ hi b)
  have sub : univ.image w ⊆ univ.erase v := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨hw j,mem_univ _⟩
  have Q := card_le_card sub
  rw [card_image_of_injective _ hwInj,card_erase_of_mem (mem_univ _),card_univ] at Q
  simp at Q

abbrev Occ (X : Type) := (Fin 3 × Fin 4) ⊕ X

def bit (S : Set (Occ X)) (x : Occ X) : F := @ite _ (x ∈ S) (Classical.propDecidable _) 1 0

@[simp] theorem bit_eq_one (S : Set (Occ X)) (x : Occ X) : bit S x = 1 ↔ x ∈ S := by
  by_cases hx : x ∈ S <;> simp [bit,hx]
@[simp] theorem bit_eq_zero (S : Set (Occ X)) (x : Occ X) : bit S x = 0 ↔ x ∉ S := by
  by_cases hx : x ∈ S <;> simp [bit,hx]
def vb (S : Set (Occ X)) (v : Fin 3) : Bits :=
  (bit S (.inl (v,0)),bit S (.inl (v,1)),bit S (.inl (v,2)),bit S (.inl (v,3)))

def Rel (M : Model (Fin 3) I X) (S : Set (Occ X)) : Prop :=
  ∃ i : I → F, ∀ v, incidence (vb S v) = M.flag i (fun x => bit S (.inr x)) v

def trio (v : Fin 3) : Set (Occ X) :=
  {p | ∃ j : Fin 4, j ≠ 3 ∧ p = .inl (v,j)}

def Minimal (M : Model (Fin 3) I X) (S : Set (Occ X)) : Prop :=
  S.Nonempty ∧ Rel M S ∧ ∀ T ⊆ S, T.Nonempty → Rel M T → T = S

theorem trio_rel (M : Model (Fin 3) I X) (v : Fin 3) : Rel M (trio v) := by
  refine ⟨fun _ => 0,fun u => ?_⟩
  have extZ (x : X) : bit (trio (X:=X) v) (.inr x) = 0 := by simp [bit,trio]
  have H : M.flag (fun _ => 0) (fun x => bit (trio v) (.inr x)) u = fun _ => 0 := by
    funext j
    cases e : M.port u j <;> simp [Model.flag,e,extZ]
  rw [H]
  apply (inactive_iff_trio _).2
  by_cases hv : u = v
  · right
    simp [vb,bit,trio,hv]
  · left
    simp [vb,bit,trio,hv,eq_comm (a:=u)]

theorem trio_nonempty (v : Fin 3) : (trio (X:=X) v).Nonempty :=
  ⟨.inl (v,0),0,(by decide),rfl⟩

theorem inactive_trio (S : Set (Occ X)) (v : Fin 3)
    (h : incidence (vb S v) = fun _ => 0)
    (hn : ∃ j, Sum.inl (v,j) ∈ S) : trio v ⊆ S := by
  obtain ⟨j,hj⟩ := hn
  rcases (inactive_iff_trio _).1 h with hZ | hT
  · exfalso
    fin_cases j
    · exact (bit_eq_zero _ _).mp (congrArg (fun b : Bits => b.1) hZ) hj
    · exact (bit_eq_zero _ _).mp (congrArg (fun b : Bits => b.2.1) hZ) hj
    · exact (bit_eq_zero _ _).mp (congrArg (fun b : Bits => b.2.2.1) hZ) hj
    · exact (bit_eq_zero _ _).mp (congrArg (fun b : Bits => b.2.2.2) hZ) hj
  · rintro p ⟨j,hj,rfl⟩
    fin_cases j
    · exact (bit_eq_one _ _).mp (congrArg (fun b : Bits => b.1) hT)
    · exact (bit_eq_one _ _).mp (congrArg (fun b : Bits => b.2.1) hT)
    · exact (bit_eq_one _ _).mp (congrArg (fun b : Bits => b.2.2.1) hT)
    · exact (hj rfl).elim

variable {D : Type*} [DecidableEq D]
def piece (own : Occ X → D) (d : D) : Set (Occ X) := {p | own p = d}
def colour (own : Occ X → D) (v : Fin 3) (j : Fin 4) : D := own (.inl (v,j))

theorem active_iff (own : Occ X → D) (v i : Fin 3) (d : D) :
    d ∈ active (colour own v) i ↔ incidence (vb (piece own d) v) i = 1 := by
  let a := colour own v
  have H (w : Fin 4 → Bool) (i : Fin 3) :
      Odd ((row i).filter (fun j => w j = true)).card ↔
      incidence (if w 0 then 1 else 0, if w 1 then 1 else 0,
        if w 2 then 1 else 0, if w 3 then 1 else 0) i = 1 := by
    have H₀ : ∀ p q r s : Bool, ∀ i : Fin 3,
        Odd ((row i).filter (fun j => (![p,q,r,s] : Fin 4 → Bool) j = true)).card ↔
        incidence (if p then 1 else 0, if q then 1 else 0,
          if r then 1 else 0, if s then 1 else 0) i = 1 := by decide +kernel
    have E : w = ![w 0,w 1,w 2,w 3] := by funext j; fin_cases j <;> rfl
    conv_lhs => rw [E]
    exact H₀ _ _ _ _ _
  have K : Odd ((row i).filter (fun j => a j = d)).card ↔ incidence (vb (piece own d) v) i = 1 := by
    let w : Fin 4 → Bool := fun j => decide (a j = d)
    have E (j : Fin 4) : (if w j then (1:F) else 0) = bit (piece own d) (.inl (v,j)) := by
      by_cases hj : a j = d <;> simp [w,hj,bit,piece,a,colour] at hj ⊢
    have hh := H w i
    rw [E 0,E 1,E 2,E 3] at hh
    simpa [w,vb] using hh
  rw [← K]
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    have hp : 0 < ((row i).filter (fun j => a j = d)).card := h.pos
    obtain ⟨k,hk⟩ := card_pos.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨k,(mem_filter.mp hk).1,(mem_filter.mp hk).2⟩,h⟩

variable {M : Model (Fin 3) I X} (G : Geometry M)
variable (own : Occ X → D)
variable (hm : ∀ d, Minimal M (piece own d))
include hm

theorem active_internal_eq {u v i j : Fin 3} {e : I}
    (hu : M.port u i = .inl e) (hv : M.port v j = .inl e) :
    active (colour own u) i = active (colour own v) j := by
  ext d
  obtain ⟨f,hf⟩ := (hm d).2.1
  rw [active_iff,active_iff, congrFun (hf u) i, congrFun (hf v) j]
  simp [Model.flag,hu,hv]

theorem active_exterior {v i : Fin 3} {x : X} (h : M.port v i = .inr x) :
    active (colour own v) i = {own (.inr x)} := by
  ext d
  obtain ⟨f,hf⟩ := (hm d).2.1
  rw [active_iff, congrFun (hf v) i]
  by_cases hd : own (.inr x) = d <;> simp [Model.flag,h,bit,piece,hd, eq_comm (a:=d)]

include G

theorem palette_le (v : Fin 3) : (palette (colour own v)).card ≤ 3 := by
  obtain ⟨i,x,hi⟩ := exterior_port G v
  apply palette_le_three _ i
  rw [active_exterior own hm hi,card_singleton]

theorem palette_transfer (v : Fin 3) (hv : (palette (colour own v)).card = 3) :
    ∃ w, v ≠ w ∧ palette (colour own w) = palette (colour own v) := by
  obtain ⟨i,hi⟩ := triple_port _ hv
  cases h : M.port v i with
  | inl e =>
    obtain ⟨w,j,hw,hj⟩ := internal_other G h
    refine ⟨w,hw.symm,?_⟩
    have H := active_subset (colour own w) j
    rw [← active_internal_eq own hm h hj,hi] at H
    exact (eq_of_subset_of_card_le H ((palette_le G own hm w).trans hv.ge)).symm
  | inr x =>
    have H := congrArg Finset.card (hi.symm.trans (active_exterior own hm h))
    simp [hv] at H

theorem exterior_twice (x : X) (d : D) (hx : own (.inr x) = d) :
    ∃ v w, v ≠ w ∧ d ∈ palette (colour own v) ∧ d ∈ palette (colour own w) := by
  obtain ⟨v,w,i,j,hn,hv,hw⟩ := G.exteriorSeen x
  refine ⟨v,w,hn,active_subset _ i ?_,active_subset _ j ?_⟩
  · rw [active_exterior own hm hv,hx]
    exact mem_singleton_self _
  · rw [active_exterior own hm hw,hx]
    exact mem_singleton_self _

variable (ha : ∀ d v, piece own d ≠ trio v)
include ha
omit G in
theorem colour_active_somewhere (v : Fin 3) (d : D)
    (hp : d ∈ palette (colour own v)) : ∃ i, d ∈ active (colour own v) i := by
  obtain ⟨j,_,hj⟩ := mem_image.mp hp
  have hn : ∃ k, Sum.inl (v,k) ∈ piece own d := ⟨j,hj⟩
  by_contra! h
  have eqZ : incidence (vb (piece own d) v) = fun _ => 0 := by
    funext i
    have hi := h i
    rw [active_iff] at hi
    have binary : ∀ b : F, b = 0 ∨ b = 1 := by decide +kernel
    exact (binary _).resolve_right hi
  exact ha d v (((hm d).2.2 _ (inactive_trio _ _ eqZ hn) (trio_nonempty v) (trio_rel M v)).symm)

theorem colour_twice (d : D) :
    ∃ v w, v ≠ w ∧ d ∈ palette (colour own v) ∧ d ∈ palette (colour own w) := by
  obtain ⟨p,hp⟩ := (hm d).1
  cases p with
  | inr x => exact exterior_twice G own hm x d hp
  | inl p =>
    obtain ⟨v,j⟩ := p
    have hv : d ∈ palette (colour own v) := mem_image.mpr ⟨j,mem_univ _,hp⟩
    obtain ⟨i,hi⟩ := colour_active_somewhere own hm ha v d hv
    cases e : M.port v i with
    | inl y =>
      obtain ⟨w,k,hn,hw⟩ := internal_other G e
      exact ⟨v,w,hn.symm,hv,active_subset _ k ((active_internal_eq own hm e hw) ▸ hi)⟩
    | inr x =>
      rw [active_exterior own hm e,mem_singleton] at hi
      exact exterior_twice G own hm x d hi.symm

/-- Structural bound for every simple cubic compressed incidence, without
membership in an enumerated catalogue and without requiring connectivity checks. -/
theorem abstract_catalogue_bound [Fintype D] : Fintype.card D ≤ 3 :=
  three_palette_bound (fun v => palette (colour own v))
    (colour_twice G own hm ha) (palette_le G own hm) (palette_transfer G own hm)

omit hm ha in
theorem abstract_cover_bound [Fintype D] (P : D → Set (Occ X))
    (hexact : ∀ x, ∃! d, x ∈ P d) (hmin : ∀ d, Minimal M (P d))
    (htrio : ∀ d v, P d ≠ trio v) : Fintype.card D ≤ 3 := by
  classical
  let own' : Occ X → D := fun x => (hexact x).exists.choose
  have eqp (d : D) : piece own' d = P d := by
    ext x
    have hm := (hexact x).exists.choose_spec
    obtain ⟨c,hc,hu⟩ := hexact x
    change own' x = d ↔ x ∈ P d
    constructor
    · intro he
      exact he ▸ (show x ∈ P (own' x) from hm)
    · intro hd
      exact (hu _ hm).trans (hu _ hd).symm
  exact abstract_catalogue_bound G own' (by simp_rw [eqp]; exact hmin)
    (by simp_rw [eqp]; exact htrio)

omit G hm ha

section TripleConstructor

variable {X : Type} [Fintype X]
variable (es : Finset (Finset (Fin 3))) (g : X → Fin 3 → ℕ)

/-- Endpoint sets are labels for internal edges; individual exterior edges
carry their position in that component's multiplicity at this vertex. -/
abbrev Inner := {e : Finset (Fin 3) // e ∈ es}
abbrev AtPort (v : Fin 3) := {e : Inner es // v ∈ e.val} ⊕ Σ x : X, Fin (g x v)

def projectPort (v : Fin 3) : AtPort es g v → Inner es ⊕ X
  | .inl e => .inl e.val
  | .inr p => .inr p.1

theorem internal_port_count (v : Fin 3) :
    Fintype.card {e : Inner es // v ∈ e.val} = (es.filter (fun e => v ∈ e)).card := by
  let e : {a : Inner es // v ∈ a.val} ≃ {a : Finset (Fin 3) // a ∈ es.filter (fun s => v ∈ s)} :=
    { toFun := fun a => ⟨a.val.val, mem_filter.mpr ⟨a.val.property,a.property⟩⟩
      invFun := fun a => ⟨⟨a.val,(mem_filter.mp a.property).1⟩,(mem_filter.mp a.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]

theorem port_count (v : Fin 3) :
    Fintype.card (AtPort es g v) = (es.filter (fun e => v ∈ e)).card + ∑ x, g x v := by
  simp only [AtPort,Fintype.card_sum,internal_port_count,Fintype.card_sigma,Fintype.card_fin]

def portNumbering (hports : ∀ v, (es.filter (fun e => v ∈ e)).card + ∑ x, g x v = 3)
    (v : Fin 3) : Fin 3 ≃ AtPort es g v :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_fin,port_count] using (hports v).symm)

def fromTriples (hports : ∀ v, (es.filter (fun e => v ∈ e)).card + ∑ x, g x v = 3) :
    Model (Fin 3) (Inner es) X where
  port v j := projectPort es g v (portNumbering es g hports v j)

def triple_geometry
    (hs : ∀ e ∈ es, (e : Finset (Fin 3)).card = 2)
    (hports : ∀ v, (es.filter (fun e => v ∈ e)).card + ∑ x, g x v = 3)
    (hg : ∀ x : X, ∃ v w : Fin 3, v ≠ w ∧ 0 < g x v ∧ 0 < g x w) :
    Geometry (fromTriples es g hports) := by
  refine ⟨Subtype.val, fun e => hs e.val e.property,Subtype.val_injective,?_,?_,?_⟩
  · intro v j k i hj hk
    change projectPort es g v (portNumbering es g hports v j) = .inl i at hj
    change projectPort es g v (portNumbering es g hports v k) = .inl i at hk
    apply (portNumbering es g hports v).injective
    cases hj' : portNumbering es g hports v j with
    | inr a => simp [hj',projectPort] at hj
    | inl a =>
      cases hk' : portNumbering es g hports v k with
      | inr b => simp [hk',projectPort] at hk
      | inl b =>
        rw [hj'] at hj
        rw [hk'] at hk
        exact congrArg Sum.inl (Subtype.ext ((Sum.inl.inj hj).trans (Sum.inl.inj hk).symm))
  · intro i v
    constructor
    · intro hv
      let e : AtPort es g v := .inl ⟨i,hv⟩
      exact ⟨(portNumbering es g hports v).symm e,
        by simp [fromTriples,e,projectPort]⟩
    · rintro ⟨j,hj⟩
      change projectPort es g v (portNumbering es g hports v j) = .inl i at hj
      cases h : portNumbering es g hports v j with
      | inl a =>
        rw [h] at hj
        have eq : a.val = i := Sum.inl.inj hj
        simpa [← eq] using a.property
      | inr a => simp [h,projectPort] at hj
  · intro x
    obtain ⟨v,w,hn,hv,hw⟩ := hg x
    let a : AtPort es g v := .inr ⟨x, ⟨0,hv⟩⟩
    let b : AtPort es g w := .inr ⟨x, ⟨0,hw⟩⟩
    exact ⟨v,w,(portNumbering es g hports v).symm a,
      (portNumbering es g hports w).symm b,hn,
      by simp [fromTriples,projectPort,a],by simp [fromTriples,projectPort,b]⟩

/-- The manuscript's simple edge set and indexed exterior multiplicity triples
are enough. No test of the size or membership of the finite catalogue is used. -/
theorem manuscript_catalogue
    (hs : ∀ e ∈ es, (e : Finset (Fin 3)).card = 2)
    (hports : ∀ v, (es.filter (fun e => v ∈ e)).card + ∑ x, g x v = 3)
    (hg : ∀ x : X, ∃ v w : Fin 3, v ≠ w ∧ 0 < g x v ∧ 0 < g x w)
    {D' : Type*} [DecidableEq D'] [Fintype D'] (P : D' → Set (Occ X))
    (hexact : ∀ x, ∃! d, x ∈ P d)
    (hmin : ∀ d, Minimal (fromTriples es g hports) (P d))
    (htrio : ∀ d v, P d ≠ trio v) : Fintype.card D' ≤ 3 :=
  abstract_cover_bound (triple_geometry es g hs hports hg) P hexact hmin htrio

end TripleConstructor

#print axioms internal_other
#print axioms exterior_port
#print axioms active_iff
#print axioms trio_rel
#print axioms abstract_catalogue_bound
#print axioms abstract_cover_bound
#print axioms triple_geometry
#print axioms manuscript_catalogue

end
end TIR2.AM13.AbstractColour
