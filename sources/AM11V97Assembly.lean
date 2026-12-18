import AM11V97Layouts
import AM11V97Spectrum
import M08V88BuildSelect

namespace TIR2.AM11.V97
open TIR2.V88.Separators TIR2.V57.Geometry TIR2.Amigo05.V70
open TIR2.CP07.V96
open scoped BigOperators
local notation "Reach" => Relation.ReflTransGen
noncomputable section
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J] (T : SimpleGraph J)
variable [Fintype T.edgeSet]
variable (hpos : ∀ j, 0 < Fintype.card (Inc T j))

def ALoc (j : J) (x y : PV T) : Prop :=
  ∃ (hx : owns T j x) (hy : owns T j y), (chooseLayout T hpos j).adj ⟨x,hx⟩ ⟨y,hy⟩

private theorem ifc_inj : Function.Injective (Function.uncurry (ifc T)) := by
  intro x y he
  exact Sum.inl.inj he

theorem locSurvivor (j : J) (d x y : PV T) (hx : owns T j x) (hy : owns T j y)
    (hxd : x ≠ d) (hyd : y ≠ d) :
    Reach (Link (ALoc T hpos j) (fun u => u ≠ d)) x y := by
  classical
  let L := chooseLayout T hpos j
  by_cases hd : owns T j d
  · have H := L.survivor ⟨d,hd⟩ ⟨x,hx⟩ ⟨y,hy⟩
      (fun e => hxd (congrArg Subtype.val e)) (fun e => hyd (congrArg Subtype.val e))
    exact reach_map Subtype.val (R := Link L.adj (fun u => u ≠ ⟨d,hd⟩))
      (S := Link (ALoc T hpos j) (fun u => u ≠ d))
      (fun a b h => ⟨fun e => h.1 (Subtype.ext e),fun e => h.2.1 (Subtype.ext e),
        a.property,b.property,h.2.2⟩) H
  · have H := L.connected ⟨x,hx⟩ ⟨y,hy⟩ trivial trivial
    exact reach_map Subtype.val (R := Link L.adj (fun _ => True))
      (S := Link (ALoc T hpos j) (fun u => u ≠ d))
      (fun a b h => ⟨fun e => hd (e ▸ a.property),fun e => hd (e ▸ b.property),
        a.property,b.property,h.2.2⟩) H

/-- The actual ring and diamond layouts certify the local data, rather than
assuming a biconnected output or the separator property. -/
def assembly : Cells (V := PV T) T where
  owns := owns T
  localAdj := ALoc T hpos
  local_symm := by
    rintro j x y ⟨hx,hy,h⟩
    exact ⟨hy,hx,(chooseLayout T hpos j).symm h⟩
  local_irrefl := by
    rintro j x ⟨hx,_,h⟩
    exact (chooseLayout T hpos j).irr ⟨x,hx⟩ h
  local_owns := by
    rintro j x y ⟨hx,hy,_⟩
    exact ⟨hx,hy⟩
  covers := by
    rintro (⟨e,b⟩|⟨l,k⟩)
    · exact ⟨e.val.out.1,Sym2.out_fst_mem _⟩
    · exact ⟨l.val,rfl⟩
  survivor := locSurvivor T hpos
  interface := ifc T
  interface_inj := ifc_inj T
  interface_owns := fun _ _ _ h => h
  shared := by
    rintro j k (⟨e,b⟩|⟨l,x⟩) hneq hj hk
    · exact ⟨e,b,(Sym2.mem_and_mem_iff hneq).mp ⟨hj,hk⟩,rfl⟩
    · exact (hneq (hj.trans hk.symm)).elim
  interface_side := fun _ _ _ h => h
  interface_edge := by
    intro e
    let j := e.val.out.1
    let f : Inc T j := ⟨e,Sym2.out_fst_mem _⟩
    exact ⟨j,f.property,f.property,(chooseLayout T hpos j).seam f⟩
  third_vertex := by
    intro e j he
    let f : Inc T j := ⟨e,he⟩
    obtain ⟨q,hq,_⟩ := (chooseLayout T hpos j).sideNeighbour f false
    exact ⟨q.val,q.property,fun hh => (chooseLayout T hpos j).irr q
      ((Subtype.ext hh : q = locSeam T j f false) ▸ hq.2),
      fun hh => hq.1 (Subtype.ext hh)⟩

theorem local_seam_all (j : J) (e : T.edgeSet) (hj : j ∈ (e : Sym2 J)) (b : Bool) :
    ∃ q, owns T j q ∧ q ≠ ifc T e (!b) ∧ q ≠ ifc T e b ∧
      ∀ y, ALoc T hpos j (ifc T e b) y ↔ y = ifc T e (!b) ∨ y = q := by
  let L := chooseLayout T hpos j
  let f : Inc T j := ⟨e,hj⟩
  have sm : L.adj (locSeam T j f b) (locSeam T j f (!b)) := by
    cases b
    · exact L.seam f
    · exact L.symm (L.seam f)
  obtain ⟨q,hq,huniq⟩ := L.sideNeighbour f b
  refine ⟨q.val,q.property,fun h => hq.1 (Subtype.ext h),fun h => L.irr q
    ((Subtype.ext h : q = locSeam T j f b) ▸ hq.2),?_⟩
  intro y
  constructor
  · rintro ⟨_,hy,ha⟩
    by_cases h : y = ifc T e (!b)
    · exact .inl h
    · exact .inr (congrArg Subtype.val (huniq ⟨y,hy⟩ ⟨fun he => h (congrArg Subtype.val he),ha⟩))
  · rintro (rfl|rfl)
    · exact ⟨hj,hj,sm⟩
    · exact ⟨hj,q.property,hq.2⟩

theorem assembly_cubic : Cubic (glued (assembly T hpos)) := by
  classical
  intro x
  rcases x with ⟨e,b⟩|⟨l,k⟩
  · have he : ∃ a c : J, e.val = s(a,c) := Sym2.ind (fun u v => ⟨u,v,rfl⟩) e.val
    obtain ⟨a,c,he⟩ := he
    have ha : a ∈ (e : Sym2 J) := by rw [he]; exact Sym2.mem_mk_left _ _
    have hc : c ∈ (e : Sym2 J) := by rw [he]; exact Sym2.mem_mk_right _ _
    have hac : a ≠ c := by
      have H := e.property
      rw [he] at H
      exact T.ne_of_adj H
    obtain ⟨u,hu,hu₁,hu₂,Au⟩ := local_seam_all T hpos a e ha b
    obtain ⟨v,hv,hv₁,hv₂,Av⟩ := local_seam_all T hpos c e hc b
    have huv : u ≠ v := by
      intro hh
      obtain ⟨f,d,heq,huq⟩ := (assembly T hpos).shared a c u hac hu (hh ▸ hv)
      have e_f : e = f := Subtype.ext (he.trans heq.symm)
      subst f
      cases b <;> cases d <;> first | exact hu₁ huq | exact hu₂ huq
    refine ⟨ifc T e (!b),u,v,Ne.symm hu₁,Ne.symm hv₁,huv,?_⟩
    intro y
    constructor
    · rintro ⟨j,hj⟩
      have ho : j ∈ (e : Sym2 J) := (assembly T hpos).interface_side e b j ((assembly T hpos).local_owns j _ _ hj).1
      rw [he,Sym2.mem_iff] at ho
      rcases ho with rfl|rfl
      · exact (Au y).mp hj |>.imp_right Or.inl
      · exact (Av y).mp hj |>.imp_right Or.inr
    · rintro (rfl|rfl|rfl)
      · exact ⟨a,(Au _).mpr (.inl rfl)⟩
      · exact ⟨a,(Au _).mpr (.inr rfl)⟩
      · exact ⟨c,(Av _).mpr (.inr rfl)⟩
  · let w := loInt T l k
    let L := chooseLayout T hpos l.val
    obtain ⟨a,b,c,hab,hac,hbc,hdeg⟩ := L.interior w ⟨l,k,rfl⟩
    refine ⟨a.val,b.val,c.val,fun h => hab (Subtype.ext h),fun h => hac (Subtype.ext h),
      fun h => hbc (Subtype.ext h),?_⟩
    intro y
    constructor
    · rintro ⟨j,hx,hy,h⟩
      have he : j = l.val := hx
      subst j
      exact ((hdeg ⟨y,hy⟩).mp h).imp (congrArg Subtype.val)
        (Or.imp (congrArg Subtype.val) (congrArg Subtype.val))
    · rintro (rfl|rfl|rfl)
      · exact ⟨l.val,w.property,a.property,(hdeg a).mpr (.inl rfl)⟩
      · exact ⟨l.val,w.property,b.property,(hdeg b).mpr (.inr (.inl rfl))⟩
      · exact ⟨l.val,w.property,c.property,(hdeg c).mpr (.inr (.inr rfl))⟩

theorem assembly_opening (l : Leaf T) :
    glued (assembly T hpos) (.inr (l,1)) (.inr (l,2)) :=
  ⟨l.val,rfl,rfl,leaf_model_opening T hpos l⟩

theorem assembly_card :
    Fintype.card (PV T) = 2 * Fintype.card T.edgeSet + 4 * Fintype.card (Leaf T) := by
  simp [mul_comm]

def assemblySpec (hbr : ∀ e : T.edgeSet, T.IsBridge e.val) :
    SplitSpec (I := T.edgeSet) (glued (assembly T hpos)) :=
  gluedSplitSpec (assembly T hpos) hbr

theorem opening_unmarked (l : Leaf T) (hbr : ∀ e : T.edgeSet, T.IsBridge e.val) (e : T.edgeSet) :
    ¬ Ends (M := assemblySpec T hpos hbr) (.inr (l,1)) (.inr (l,2)) e := by
  intro h
  rcases h with ⟨h,_⟩|⟨h,_⟩ <;> cases h

#print axioms assembly
#print axioms assembly_cubic
#print axioms assembly_opening
#print axioms assemblySpec
end
end TIR2.AM11.V97
