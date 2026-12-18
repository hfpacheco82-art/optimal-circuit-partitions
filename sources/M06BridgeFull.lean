import M06BridgeLiteral

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72

namespace M06.Bridge

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

abbrev FullCols := {m : V → Mask // minimal L m}

noncomputable instance : Fintype (FullCols L) := Fintype.ofFinite _

def originalMask : FullCols L → V → Mask := Subtype.val

def buildPartition (hu : eligible G Finset.univ) : Option V ↪ FullCols L where
  toFun a := ⟨partitionCols a, (partition_attains L hu.1
    (by simpa only [allEdgesInside] using hu.2.1)).1 a⟩
  inj' a b hab := by
    letI : Nonempty V := Nonempty.intro hu.1.choose
    obtain ⟨p,hp⟩ := owner_every_part a
    have hh := (partition_owns p a).2 hp
    have hmask : partitionCols a = partitionCols b := congrArg Subtype.val hab
    rw [hmask] at hh
    exact hp.symm.trans ((partition_owns p b).1 hh)

theorem original_value_unique_of_geometry (q : V → ℚ) (hu : eligible G Finset.univ)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q) (hunit : (∑ v,q v) = 1)
    (rigid : ∀ D : OptimalData G (fun v => (q v : ℝ)),
      (∀ u i v j, D.sels u i = D.sels v j → (D.localFace u).T i = (D.localFace v).T j) → Canonical G D) :
    ∃! z : FullCols L → ℝ, LPFeasible (originalMask L) z ∧
      (∑ c, z c) = (Fintype.card V:ℝ) + 1 ∧
      ∀ w : FullCols L → ℝ, LPFeasible (originalMask L) w → (∑ c,w c) ≤ ∑ c,z c := by
  letI : Nonempty V := Nonempty.intro hu.1.choose
  have H := exact_at_one_total_budget L (originalMask L) q
    (fun c => c.property) hq hb hunit (buildPartition L hu) (fun _ => rfl)
  obtain ⟨z,hz,hval,hmax⟩ := H
  refine ⟨z,⟨hz,hval,hmax⟩,?_⟩
  intro w hw
  have hs₁ := literal_unique_optimum_of_geometry L (originalMask L) z q
    (fun c => c.property) Subtype.val_injective hz hq hb hu hunit hval rigid
    (buildPartition L hu) (fun _ => rfl)
  have hs₂ := literal_unique_optimum_of_geometry L (originalMask L) w q
    (fun c => c.property) Subtype.val_injective hw.1 hq hb hu hunit hw.2.1 rigid
    (buildPartition L hu) (fun _ => rfl)
  funext c
  by_cases h : c ∈ Set.range (buildPartition L hu)
  · exact (hs₂.1 c h).trans (hs₁.1 c h).symm
  · exact (hs₂.2 c h).trans (hs₁.2 c h).symm

end M06.Bridge
