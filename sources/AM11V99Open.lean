import CP07V98Switch
import CP07V99CoverLift

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99.AM11
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

abbrev OpenRows (e : E) := {f : E // f ≠ e}
def openSig (e : E) (p : V × Fin 4) (f : OpenRows e) : ZMod 2 :=
  signature L p f.val

def halfSig (s : V) (e : E) (p : V × Fin 4) : ZMod 2 :=
  if p.1 = s then signature L p e else 0

def halfAt (s : V) (e : E) (m : V → Mask) : ZMod 2 :=
  ∑ p ∈ toPointSet m, halfSig L s e p

theorem halfAt_eq (s : V) (e : E) (m : V → Mask) :
    halfAt L s e m = if e ∈ localActive L m s then 1 else 0 := by
  classical
  unfold halfAt toPointSet
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [halfSig]
  trans (∑ v : V, if v = s then
    ∑ j : Fin 4, if selected (m v) j then signature L (v,j) e else 0 else 0)
  · apply Finset.sum_congr rfl
    intro v _
    by_cases h : v = s <;> simp [h]
  · rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
    exact local_syndrome L m s e

theorem closed_row (e : E) {s t : V} (hne : s ≠ t) (hend : G.ends e = {s,t})
    (m : V → Mask) :
    (∑ p ∈ toPointSet m, signature L p e) = halfAt L s e m + halfAt L t e m := by
  unfold halfAt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨v,j⟩ _
  by_cases hs : v = s
  · subst v; simp [halfSig,hne]
  · by_cases ht : v = t
    · subst v; simp [halfSig,hne.symm]
    · simp [halfSig,hs,ht,signature,hend]

/-- Pull a minimal opened column back to the full binary dependence.
Both half flags agree, as they do for closed pieces and passages. -/
theorem closeMinimal (e : E) {s t : V} (hne : s ≠ t) (hend : G.ends e = {s,t})
    (m : V → Mask)
    (hopen : _root_.M08.V85.Circuit (openSig L e) (toPointSet m))
    (hhalf : halfAt L s e m = halfAt L t e m) :
    minimal L m := by
  apply (literalCircuit_iff_minimal L m).mp
  refine restore_row_minimal (signature L) (fun f => f ≠ e) _ hopen.1 ?_ ?_
  · intro f
    by_cases hf : f = e
    · subst f
      rw [closed_row L e hne hend, hhalf]
      have h : ∀ a : ZMod 2, a+a=0 := by decide
      exact h _
    · exact hopen.2.1 ⟨f,hf⟩
  · intro A hAS hn hz
    exact hopen.2.2 A hAS hn (fun f => hz f.val f.property)

theorem halfAt_trio (s : V) (e : E) (v : V) :
    halfAt L s e (singleTrio v) = 0 := by
  rw [halfAt_eq, singleTrio_no_flag L v s]
  simp

theorem halfAt_stars (s : V) (e : E) (he : s ∈ G.ends e) :
    halfAt L s e (fun _ => TIR2.Amigo05.V70.starMask) = 1 := by
  obtain ⟨j,hj⟩ := port_onto L s e ((mem_ports G s e).mpr he)
  rw [halfAt_eq,← hj]
  have h : flagAt TIR2.Amigo05.V70.starMask j = true :=
    flagAt_starMask true j
  rw [if_pos ((mem_localActive_flag L _ s j).mpr h)]

#print axioms closeMinimal
#print axioms halfAt_stars
end TIR2.CP07.V99.AM11
