import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
namespace TIR2.AM13.Kernel
abbrev F := ZMod 2
abbrev Bits := F × F × F × F

def incidence (b : Bits) : Fin 3 → F :=
  ![b.2.1 + b.2.2.1 + b.2.2.2, b.1 + b.2.2.1 + b.2.2.2,
    b.1 + b.2.1 + b.2.2.2]

def lift (t : F) (f : Fin 3 → F) : Bits :=
  (t + f 0, t + f 1, t + f 2, f 0 + f 1 + f 2)

def recover (b : Bits) : F := b.1 + b.2.1 + b.2.2.1 + b.2.2.2

theorem incidence_lift :
    ∀ (t : F) (f : Fin 3 → F), incidence (lift t f) = f := by decide +kernel

theorem recover_lift :
    ∀ (t : F) (f : Fin 3 → F), recover (lift t f) = t := by decide +kernel

theorem lift_recover :
    ∀ (b : Bits), lift (recover b) (incidence b) = b := by decide +kernel

/-- Vanishing port flags means either no occurrence or precisely the canonical trio. -/
theorem inactive_iff_trio (b : Bits) : incidence b = (fun _ => 0) ↔
    b = (0,0,0,0) ∨ b = (1,1,1,0) := by
  obtain ⟨b0,b1,b2,b3⟩ := b
  have H : ∀ b0 b1 b2 b3 : F, incidence (b0,b1,b2,b3) = (fun _ => 0) ↔
      (b0,b1,b2,b3) = (0,0,0,0) ∨ (b0,b1,b2,b3) = (1,1,1,0) := by decide +kernel
  exact H _ _ _ _

structure Model (V I C : Type) where
  port : V → Fin 3 → I ⊕ C

namespace Model
variable {V I C : Type} (M : Model V I C)

def flag (i : I → F) (c : C → F) (v : V) (j : Fin 3) : F :=
  Sum.elim i c (M.port v j)

def FlagKernel :=
  {x : (V → Bits) × (I → F) × (C → F) //
    ∀ v, incidence (x.1 v) = M.flag x.2.1 x.2.2 v}

def parameterEquiv : ((V → F) × (I → F) × (C → F)) ≃ M.FlagKernel where
  toFun p := ⟨(fun v => lift (p.1 v) (M.flag p.2.1 p.2.2 v), p.2), fun _ =>
    incidence_lift _ _⟩
  invFun x := (fun v => recover (x.val.1 v), x.val.2)
  left_inv p := by
    apply Prod.ext
    · funext v
      exact recover_lift _ _
    · rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · funext v
      change lift (recover (x.val.1 v)) (M.flag x.val.2.1 x.val.2.2 v) = _
      rw [← x.property v]
      exact lift_recover _
    · rfl

def OccKernel :=
  {x : (V → Bits) × (C → F) // ∃ i : I → F, ∀ v,
    incidence (x.1 v) = M.flag i x.2 v}

noncomputable def eraseInternal (h : ∀ i : I, ∃ v j, M.port v j = Sum.inl i) :
    M.FlagKernel ≃ M.OccKernel := by
  classical
  refine Equiv.ofBijective
    (fun x => ⟨(x.val.1, x.val.2.2), x.val.2.1, x.property⟩) ⟨?_, ?_⟩
  · intro x y he
    have hh : (x.val.1,x.val.2.2) = (y.val.1,y.val.2.2) := congrArg (fun z : M.OccKernel => z.val) he
    have h1 : x.val.1 = y.val.1 := congrArg (fun z : (V → Bits) × (C → F) => z.1) hh
    have h2 : x.val.2.2 = y.val.2.2 := congrArg (fun z : (V → Bits) × (C → F) => z.2) hh
    apply Subtype.ext
    apply Prod.ext h1
    apply Prod.ext _ h2
    funext i
    obtain ⟨v,j,hj⟩ := h i
    have hx := congrFun (x.property v) j
    have hy := congrFun (y.property v) j
    simp [flag,hj] at hx hy
    rw [← hx, ← hy]
    exact congrArg (fun b => incidence b j) (congrFun h1 v)
  · intro x
    obtain ⟨i,hi⟩ := x.property
    exact ⟨⟨(x.val.1,i,x.val.2),hi⟩,Subtype.ext rfl⟩

noncomputable def occurrenceEquiv (h : ∀ i : I, ∃ v j, M.port v j = Sum.inl i) :
    ((V → F) × (I → F) × (C → F)) ≃ M.OccKernel :=
  (M.parameterEquiv).trans (M.eraseInternal h)

theorem kernel_cardinality [Fintype V] [Fintype I] [Fintype C]
    [Fintype M.OccKernel] (h : ∀ i : I, ∃ v j, M.port v j = Sum.inl i) :
    Fintype.card M.OccKernel = 2 ^ (Fintype.card V + Fintype.card I + Fintype.card C) := by
  classical
  rw [← Fintype.card_congr (M.occurrenceEquiv h)]
  simp [pow_add,mul_assoc]

end Model
#print axioms incidence_lift
#print axioms recover_lift
#print axioms lift_recover
#print axioms inactive_iff_trio
#print axioms Model.parameterEquiv
#print axioms Model.eraseInternal
#print axioms Model.occurrenceEquiv
#print axioms Model.kernel_cardinality
end TIR2.AM13.Kernel
