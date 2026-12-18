import AM13Kernel
namespace TIR2.AM13.Kernel

theorem incidence_add (x y : Bits) (j : Fin 3) :
    incidence (x+y) j = incidence x j + incidence y j := by
  fin_cases j <;> simp [incidence,add_assoc,add_comm,add_left_comm]

theorem incidence_smul (t : F) (x : Bits) (j : Fin 3) :
    incidence (t • x) j = t * incidence x j := by
  fin_cases j <;> simp [incidence,mul_add]

namespace Model
variable {V I C : Type} (M : Model V I C)

def submodule : Submodule F ((V → Bits) × (C → F)) where
  carrier := {x | ∃ i : I → F, ∀ v, incidence (x.1 v) = M.flag i x.2 v}
  zero_mem' := by
    refine ⟨0,fun v => ?_⟩
    funext j
    fin_cases j <;> simp [flag,incidence]
  add_mem' := by
    rintro x y ⟨i,hi⟩ ⟨i',hi'⟩
    refine ⟨i+i',fun v => ?_⟩
    funext j
    change incidence (x.1 v + y.1 v) j = _
    rw [incidence_add,hi,hi']
    simp only [flag]
    cases M.port v j <;> rfl
  smul_mem' := by
    rintro t x ⟨i,hi⟩
    refine ⟨t • i,fun v => ?_⟩
    funext j
    change incidence (t • x.1 v) j = _
    rw [incidence_smul,hi]
    simp only [flag]
    cases M.port v j <;> rfl

noncomputable def linearEquiv (h : ∀ i : I, ∃ v j, M.port v j = Sum.inl i) :
    ((V → F) × (I → F) × (C → F)) ≃ₗ[F] M.submodule where
  toEquiv := M.occurrenceEquiv h
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · funext v
      change lift (x.1 v + y.1 v) (M.flag (x.2.1 + y.2.1) (x.2.2 + y.2.2) v) =
        lift (x.1 v) (M.flag x.2.1 x.2.2 v) + lift (y.1 v) (M.flag y.2.1 y.2.2 v)
      have hh (j : Fin 3) : M.flag (x.2.1+y.2.1) (x.2.2+y.2.2) v j =
          M.flag x.2.1 x.2.2 v j + M.flag y.2.1 y.2.2 v j := by
        simp only [flag]; cases M.port v j <;> rfl
      simp [lift, hh, add_assoc,add_comm,add_left_comm]
    · rfl
  map_smul' t x := by
    apply Subtype.ext
    apply Prod.ext
    · funext v
      change lift (t * x.1 v) (M.flag (t • x.2.1) (t • x.2.2) v) =
        t • lift (x.1 v) (M.flag x.2.1 x.2.2 v)
      have hh (j : Fin 3) : M.flag (t • x.2.1) (t • x.2.2) v j =
          t * M.flag x.2.1 x.2.2 v j := by
        simp only [flag]; cases M.port v j <;> rfl
      simp [lift, hh, mul_add]
    · rfl

theorem dimension [Fintype V] [Fintype I] [Fintype C]
    (h : ∀ i : I, ∃ v j, M.port v j = Sum.inl i) :
    Module.finrank F M.submodule = Fintype.card V + Fintype.card I + Fintype.card C := by
  classical
  rw [← (M.linearEquiv h).finrank_eq]
  simp [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,add_assoc]

/-- The exhaustive test only compares the two sides at each incidence:
no freely chosen internal flags occur in this test. -/
def Exhaustive (b : V → Bits) (c : C → F) : Prop :=
  (∀ v j q, M.port v j = Sum.inr q → incidence (b v) j = c q) ∧
  (∀ v j w l i, M.port v j = Sum.inl i → M.port w l = Sum.inl i →
    incidence (b v) j = incidence (b w) l)

theorem exhaustive_iff (b : V → Bits) (c : C → F)
    (h : ∀ i : I, ∃ v j, M.port v j = Sum.inl i) :
    M.Exhaustive b c ↔ ∃ i : I → F, ∀ v, incidence (b v) = M.flag i c v := by
  constructor
  · intro hx
    classical
    choose w l hl using h
    refine ⟨fun i => incidence (b (w i)) (l i), fun v => ?_⟩
    funext j
    cases hp : M.port v j with
    | inl i => simpa [flag,hp] using hx.2 v j (w i) (l i) i hp (hl i)
    | inr q => simpa [flag,hp] using hx.1 v j q hp
  · rintro ⟨i,hi⟩
    refine ⟨?_,?_⟩
    · intro v j q hp
      simpa [flag,hp] using congrFun (hi v) j
    · intro v j w l q hv hw
      have hh₁ : incidence (b v) j = i q := by simpa [flag,hv] using congrFun (hi v) j
      have hh₂ : incidence (b w) l = i q := by simpa [flag,hw] using congrFun (hi w) l
      exact hh₁.trans hh₂.symm

theorem exhaustive_iff_generated (b : V → Bits) (c : C → F)
    (h : ∀ i : I, ∃ v j, M.port v j = Sum.inl i) :
    M.Exhaustive b c ↔
      ∃ (t : V → F) (i : I → F), b = fun v => lift (t v) (M.flag i c v) := by
  rw [M.exhaustive_iff b c h]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨fun v => recover (b v), i, ?_⟩
    funext v
    rw [← hi v, lift_recover]
  · rintro ⟨t,i,rfl⟩
    exact ⟨i,fun v => incidence_lift _ _⟩

#print axioms exhaustive_iff
#print axioms exhaustive_iff_generated
#print axioms incidence_add
#print axioms incidence_smul
#print axioms submodule
#print axioms linearEquiv
#print axioms dimension
end Model
end TIR2.AM13.Kernel
