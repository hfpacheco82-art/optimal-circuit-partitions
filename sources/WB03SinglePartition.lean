import CP07V99Singleton
import M06BridgeSyndrome
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)
/-- Exact covering by minimal physical masks. Once every trio away from a is
present, the complete family of masks is forced, including the global stars. -/
theorem singleton_partition (conn : DeleteConnected G) (a : V) (m : I → V → Mask)
    (hm : ∀ i, minimal L (m i))
    (cover : ∀ v j, ∃! i, selected (m i v) j = true)
    (trios : ∀ v, v ≠ a → ∃ i, m i = singleTrio v) :
    Set.range m = Set.range (singleTrio : V → V → Mask) ∪
      {fun _ => TIR2.Amigo05.V70.starMask} := by
  classical
  have classify (i : I) (hn : ¬∃ v, v ≠ a ∧ m i = singleTrio v) :
      m i = singleTrio a ∨ m i = fun _ => TIR2.Amigo05.V70.starMask := by
    apply single_changed_circuit L conn a (hm i)
    intro v hv
    have hv' : v ≠ a := by simpa using hv
    obtain ⟨j,hj⟩ := trios v hv'
    have hne : i ≠ j := fun he => hn ⟨v,hv',he ▸ hj⟩
    have H (p : Fin 3) : selected (m i v) p.castSucc = false := by
      apply Bool.eq_false_iff.mpr
      intro hi
      have hh : selected (m j v) p.castSucc = true := by
        rw [hj]
        fin_cases p <;> simp [singleTrio,cornerTrio,selected]
      obtain ⟨w,_,hw⟩ := cover v p.castSucc
      exact hne ((hw i hi).trans (hw j hh).symm)
    exact Prod.ext (H 0) (Prod.ext (H 1) (Prod.ext (H 2) rfl))
  have allm (i : I) : (∃ v, m i = singleTrio v) ∨ m i = fun _ => TIR2.Amigo05.V70.starMask := by
    by_cases h : ∃ v, v ≠ a ∧ m i = singleTrio v
    · obtain ⟨v,_,he⟩ := h
      exact Or.inl ⟨v,he⟩
    · exact (classify i h).imp_left (fun he => ⟨a,he⟩)
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    rcases allm i with ⟨v,h⟩|h
    · exact Or.inl ⟨v,h.symm⟩
    · exact Or.inr h
  · rintro (⟨v,rfl⟩|h)
    · obtain ⟨i,hi,_⟩ := cover v 0
      rcases allm i with ⟨w,hw⟩|hw
      · by_cases eq : v=w
        · exact ⟨i,eq ▸ hw⟩
        · simp [hw,singleTrio,eq,selected,zeroMask] at hi
      · simp [hw,TIR2.Amigo05.V70.starMask,selected] at hi
    · obtain ⟨i,hi,_⟩ := cover a 3
      rcases allm i with ⟨w,hw⟩|hw
      · by_cases eq : a=w <;> simp [hw,singleTrio,eq,cornerTrio,zeroMask,selected] at hi
      · exact ⟨i,hw.trans (Set.mem_singleton_iff.mp h).symm⟩
end TIR2.CP07.V99.WB03
