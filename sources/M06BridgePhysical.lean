import M06BridgeSyndrome

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72

namespace M06.Bridge

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

abbrev PhysicalCols := {S : Finset (V × Fin 4) // IsLiteralCircuit L S}
noncomputable instance : Fintype (PhysicalCols L) := Fintype.ofFinite _

def physicalEquiv : FullCols L ≃ PhysicalCols L where
  toFun c := ⟨toPointSet c.1,(literalCircuit_iff_minimal L c.1).2 c.2⟩
  invFun c := ⟨fromPointSet c.1,(literalCircuit_iff_minimal L (fromPointSet c.1)).1
    (by have h : pointSetEquiv (fromPointSet c.1) = c.1 := pointSetEquiv.right_inv c.1; rw [show toPointSet (fromPointSet c.1) = c.1 from h]; exact c.property)⟩
  left_inv c := Subtype.ext (pointSetEquiv.left_inv c.1)
  right_inv c := Subtype.ext (pointSetEquiv.right_inv c.1)

def PhysicalFeasible (z : PhysicalCols L → ℝ) : Prop :=
  (∀ c, 0 ≤ z c) ∧
  (∀ p : V × Fin 4, ∑ c, z c * (if p∈c.1 then 1 else 0)=1) ∧
  (∀ H : Finset (V × Fin 4), Odd H.card →
    1 ≤ ∑ c, z c * (if Odd (H ∩ c.1).card then 1 else 0))

theorem physical_feasible_iff (z : PhysicalCols L → ℝ) :
    PhysicalFeasible L z ↔ LPFeasible (originalMask L) (z ∘ physicalEquiv L) := by
  have he (f : Finset (V × Fin 4) → ℝ) :
      ∑ c : FullCols L, (z ∘ physicalEquiv L) c * f (pointColumn (originalMask L) c) =
        ∑ c : PhysicalCols L, z c * f c.1 :=
    (physicalEquiv L).sum_comp (fun c : PhysicalCols L => z c * f c.1)
  unfold PhysicalFeasible LPFeasible
  have hnn : (∀ c : PhysicalCols L, 0 ≤ z c) ↔ ∀ c : FullCols L, 0 ≤ (z ∘ physicalEquiv L) c := by
    constructor
    · exact fun hz c => hz _
    · intro hz c
      obtain ⟨a,rfl⟩ := (physicalEquiv L).surjective c
      exact hz a
  rw [hnn]
  have hd : (∀ p : V × Fin 4, (∑ c : PhysicalCols L, z c * (if p∈c.1 then 1 else 0))=1) ↔
      (∀ p, (∑ c, (z ∘ physicalEquiv L) c * (if p∈pointColumn (originalMask L) c then 1 else 0))=1) := by
    constructor <;> intro H p
    · rw [he (fun S => if p ∈ S then 1 else 0)]; exact H p
    · rw [← he (fun S => if p ∈ S then 1 else 0)]; exact H p
  rw [hd]
  have ho : (∀ H : Finset (V × Fin 4), Odd H.card →
      1 ≤ ∑ c : PhysicalCols L, z c * (if Odd (H ∩ c.1).card then 1 else 0)) ↔
        (∀ H : Finset (V × Fin 4), Odd H.card →
        1 ≤ ∑ c, (z ∘ physicalEquiv L) c * (if Odd (H ∩ pointColumn (originalMask L) c).card then 1 else 0)) := by
    constructor <;> intro H h ho
    · rw [he (fun S => if Odd (h ∩ S).card then 1 else 0)]; exact H h ho
    · rw [← he (fun S => if Odd (h ∩ S).card then 1 else 0)]; exact H h ho
  rw [ho]

theorem physical_value_unique_of_geometry (q : V → ℚ) (hu : eligible G Finset.univ)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q) (hunit : (∑ v,q v) = 1)
    (rigid : ∀ D : OptimalData G (fun v => (q v : ℝ)),
      (∀ u i v j, D.sels u i = D.sels v j → (D.localFace u).T i = (D.localFace v).T j) → Canonical G D) :
    ∃! z : PhysicalCols L → ℝ, PhysicalFeasible L z ∧
      (∑ c, z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : PhysicalCols L → ℝ, PhysicalFeasible L w → (∑ c,w c) ≤ ∑ c,z c := by
  let e := physicalEquiv L
  have hsum (z : PhysicalCols L → ℝ) : ∑ c : FullCols L, (z ∘ e) c = ∑ c : PhysicalCols L,z c :=
    e.sum_comp z
  obtain ⟨z,hz,huni⟩ := original_value_unique_of_geometry L q hu hq hb hunit rigid
  let zp : PhysicalCols L → ℝ := z ∘ e.symm
  have hzp : zp ∘ e = z := by funext c; simp [zp,e]
  have hfeas : PhysicalFeasible L zp :=
    (physical_feasible_iff L zp).2 (hzp.symm ▸ hz.1)
  have heq : ∑ c : PhysicalCols L, zp c = ∑ c : FullCols L, z c :=
    (hsum zp).symm.trans (congrArg (fun f : FullCols L → ℝ => ∑ c,f c) hzp)
  have H (w : PhysicalCols L → ℝ) (hw : PhysicalFeasible L w) : (∑ c,w c) ≤ ∑ c,zp c := by
    rw [← hsum w,heq]
    exact hz.2.2 _ ((physical_feasible_iff L w).1 hw)
  refine ⟨zp,⟨hfeas,heq.trans hz.2.1,H⟩,?_⟩
  intro w hw
  have hval : ∑ c : FullCols L, (w ∘ e) c = (Fintype.card V:ℝ) + 1 :=
    (hsum w).trans hw.2.1
  have hopt (u : FullCols L → ℝ) (hu : LPFeasible (originalMask L) u) :
      (∑ c,u c) ≤ ∑ c : FullCols L, (w ∘ e) c := by
    rw [hval,← hz.2.1]
    exact hz.2.2 u hu
  have hew := huni (w ∘ e) ⟨(physical_feasible_iff L w).1 hw.1,hval,hopt⟩
  funext c
  simpa [zp,e] using congrFun hew (e.symm c)


/-- The optimum value itself does not rely on the v77 rigidity argument. -/
theorem physical_value_of_budget (q : V → ℚ) (hu : eligible G Finset.univ)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q) (hunit : (∑ v,q v) = 1) :
    ∃ z : PhysicalCols L → ℝ, PhysicalFeasible L z ∧
      (∑ c, z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : PhysicalCols L → ℝ, PhysicalFeasible L w → (∑ c,w c) ≤ ∑ c,z c := by
  let e := physicalEquiv L
  have hsum (z : PhysicalCols L → ℝ) : ∑ c : FullCols L, (z ∘ e) c = ∑ c : PhysicalCols L,z c :=
    e.sum_comp z
  obtain ⟨z,hz,hval,hmax⟩ := exact_at_one_total_budget L (originalMask L) q
    (fun c => c.property) hq hb hunit (buildPartition L hu) (fun _ => rfl)
  let zp : PhysicalCols L → ℝ := z ∘ e.symm
  have hzp : zp ∘ e = z := by funext c; simp [zp,e]
  have heq : ∑ c : PhysicalCols L, zp c = ∑ c : FullCols L, z c :=
    (hsum zp).symm.trans (congrArg (fun f : FullCols L → ℝ => ∑ c,f c) hzp)
  refine ⟨zp, (physical_feasible_iff L zp).2 (hzp.symm ▸ hz), heq.trans hval, ?_⟩
  intro w hw
  rw [← hsum w,heq]
  exact hmax _ ((physical_feasible_iff L w).1 hw)

end M06.Bridge
