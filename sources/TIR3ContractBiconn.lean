import M08V88Graph

namespace TIR3.ContractBiconn
open TIR2.V88.Separators Relation
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop)
variable {a v : V} (av : a ≠ v)

abbrev Contracted (v : V) := {w : V // w ≠ v}

def project (x : V) : Contracted v :=
  if h : x = v then ⟨a,av⟩ else ⟨x,h⟩

theorem project_of_ne {x : V} (h : x ≠ v) : project av x = ⟨x,h⟩ := dif_neg h
theorem project_removed : project av v = ⟨a,av⟩ := dif_pos rfl
theorem project_a : project av a = ⟨a,av⟩ := project_of_ne av av

theorem project_val (x : Contracted v) : project av x.val = x := project_of_ne av x.property

def quotientAdj (x y : Contracted v) : Prop :=
  x ≠ y ∧ ∃ x' y', project av x' = x ∧ project av y' = y ∧ adj x' y'

theorem quotient_symm (sym : Symmetric adj) : Symmetric (quotientAdj adj av) :=
  fun _ _ h => ⟨h.1.symm,h.2.elim fun x hx => hx.elim fun y hy => ⟨y,x,hy.2.1,hy.1,sym hy.2.2⟩⟩

theorem quotient_irr : Irreflexive (quotientAdj adj av) := fun _ h => h.1 rfl

theorem quotient_image_reach (P : V → Prop) (Q : Contracted v → Prop)
    (imp : ∀ x, P x → Q (project av x)) {x y : V}
    (p : ReflTransGen (Link adj P) x y) :
    ReflTransGen (Link (quotientAdj adj av) Q) (project av x) (project av y) := by
  induction p with
  | refl => exact .refl
  | @tail b c path h ih =>
    by_cases eq : project av b = project av c
    · exact eq ▸ ih
    · exact ih.tail ⟨imp _ h.1,imp _ h.2.1,eq,_,_,rfl,rfl,h.2.2⟩

theorem quotient_biconn (bc : Biconn adj) (nonSep : Conn adj (DeleteTwo a v)) :
    Biconn (quotientAdj adj av) := by
  intro z x y hx hy
  let P (w : V) := project av w ≠ z
  have px : P x.val := by simpa [P,project_val] using hx
  have py : P y.val := by simpa [P,project_val] using hy
  have path : ReflTransGen (Link adj P) x.val y.val := by
    by_cases hz : z = ⟨a,av⟩
    · have equiv (w : V) : P w ↔ DeleteTwo a v w := by
        by_cases wv : w = v
        · subst w; simp [P,hz,project_removed,DeleteTwo]
        · rw [show P w ↔ project av w ≠ z from Iff.rfl,project_of_ne av wv,hz]
          simp [DeleteTwo,wv,Subtype.ext_iff]
      exact link_mono adj (fun w h => (equiv w).mpr h) (nonSep _ _ ((equiv _).mp px) ((equiv _).mp py))
    · have equiv (w : V) : P w ↔ w ≠ z.val := by
        by_cases wv : w = v
        · subst w; simp [P,project_removed,Ne.symm hz,Ne.symm z.property]
        · rw [show P w ↔ project av w ≠ z from Iff.rfl,project_of_ne av wv]
          simp [Subtype.ext_iff]
      exact link_mono adj (fun w h => (equiv w).mpr h) (bc z.val _ _ ((equiv _).mp px) ((equiv _).mp py))
  have p := quotient_image_reach adj av P (· ≠ z) (fun _ h => h) path
  simpa only [project_val] using p

end TIR3.ContractBiconn

#print axioms TIR3.ContractBiconn.quotient_biconn
