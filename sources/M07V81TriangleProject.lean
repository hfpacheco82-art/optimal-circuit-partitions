import M07V81TriangleGraph
import M06BridgeOutside

namespace TIR2.V81.Triangle
open TIR2.V57.Geometry TIR2.Amigo05.V70
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : Network V E} (L : Labelling H)
abbrev Patch (V : Type*) := TrVertex V → Mask

def extSet (m : Patch V) : Finset E :=
  Finset.univ.filter (fun e => Sum.inr e ∈ activeEdges (trLabel L) m)

def extFlags (m : Patch V) (v : V) : Flags :=
  (decide (L.port v 0 ∈ extSet L m),decide (L.port v 1 ∈ extSet L m),
    decide (L.port v 2 ∈ extSet L m))

def intFlags (m : Patch V) (v : V) : Flags :=
  (decide (Sum.inl (v,2) ∈ activeEdges (trLabel L) m),
   decide (Sum.inl (v,0) ∈ activeEdges (trLabel L) m),
   decide (Sum.inl (v,1) ∈ activeEdges (trLabel L) m))

theorem active_trPort (m : Patch V) (hm : coherent (trLabel L) m) (u : TrVertex V) (i : Fin 3) :
    (trPortFun L u i ∈ activeEdges (trLabel L) m) ↔ flagAt (m u) i = true := by
  let K := trLabel L
  change K.port u i ∈ activeEdges K m ↔ _
  have hport : K.port u i ∈ ports (Tr L) u := by
    rw [← K.onboard]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have act : K.port u i ∈ activeEdges K m ↔ K.port u i ∈ localActive K m u := by
    rw [← active_inter_eq K m hm u]
    simp [hport]
  rw [act]
  simp [localActive]

theorem active_trPort_bit (m : Patch V) (hm : coherent (trLabel L) m) (u : TrVertex V)
    (i : Fin 3) :
    decide (trPortFun L u i ∈ activeEdges (trLabel L) m) = flagAt (m u) i := by
  have hh := active_trPort L m hm u i
  cases h : flagAt (m u) i
  · have hn : ¬ trPortFun L u i ∈ activeEdges (trLabel L) m := by simpa [h] using hh
    simp [hn]
  · have hp : trPortFun L u i ∈ activeEdges (trLabel L) m := by simpa [h] using hh
    simp [hp]

theorem block_flags (m : Patch V) (hm : coherent (trLabel L) m) (v : V) :
    let e := extFlags L m v
    let i := intFlags L m v
    flags (m (v,0)) = (e.1,i.1,i.2.2) ∧
    flags (m (v,1)) = (e.2.1,i.1,i.2.1) ∧
    flags (m (v,2)) = (e.2.2,i.2.2,i.2.1) := by
  have h (u : TrVertex V) (j : Fin 3) := (active_trPort_bit L m hm u j).symm
  have h00 := h (v,0) 0
  have h01 := h (v,0) 1
  have h02 := h (v,0) 2
  have h10 := h (v,1) 0
  have h11 := h (v,1) 1
  have h12 := h (v,1) 2
  have h20 := h (v,2) 0
  have h21 := h (v,2) 1
  have h22 := h (v,2) 2
  simp [trPortFun,flagAt,leftOmit,rightOmit] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  dsimp only [extFlags,intFlags]
  have proj (f : E) : decide (f ∈ extSet L m) =
      decide (Sum.inr f ∈ activeEdges (trLabel L) m) := by
    by_cases h : Sum.inr f ∈ activeEdges (trLabel L) m <;> simp [extSet,h]
  simp only [proj]
  exact ⟨Prod.ext h00 (Prod.ext h01 h02), Prod.ext h10 (Prod.ext h11 h12),
    Prod.ext h20 (Prod.ext h21 h22)⟩

def blockPrice (r : ℝ) (m : Patch V) (v : V) : ℝ :=
  localPrice r (m (v,0)) + localPrice r (m (v,1)) + localPrice r (m (v,2))

theorem block_lower (m : Patch V) (hm : coherent (trLabel L) m) (v : V)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1/18) :
    interface r (extFlags L m v) (intFlags L m v) ≤ blockPrice r m v := by
  obtain ⟨h0,h1,h2⟩ := block_flags L m hm v
  have low (j : Fin 3) := (local_bound_and_tight r hr₀ hr₁ (m (v,j))).1
  simpa only [interface,blockPrice,← h0,← h1,← h2] using
    add_le_add (add_le_add (low 0) (low 1)) (low 2)

theorem block_lower_tight (m : Patch V) (hm : coherent (trLabel L) m) (v : V)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1/18) :
    interfaceMin r (extFlags L m v) ≤ blockPrice r m v ∧
      (blockPrice r m v = interfaceMin r (extFlags L m v) ↔
        intFlags L m v = interfaceWinner (extFlags L m v) ∧
          ∀ j : Fin 3, m (v,j) = localWinner (flags (m (v,j)))) := by
  obtain ⟨h0,h1,h2⟩ := block_flags L m hm v
  have low (j : Fin 3) := local_bound_and_tight r hr₀ hr₁ (m (v,j))
  obtain ⟨a,b⟩ := interface_bound_and_tight r hr₀ hr₁ (extFlags L m v) (intFlags L m v)
  have c := block_lower L m hm v r hr₀ hr₁
  refine ⟨a.trans c,?_⟩
  have eqInt : interface r (extFlags L m v) (intFlags L m v) =
      localMin r (flags (m (v,0))) + localMin r (flags (m (v,1))) +
        localMin r (flags (m (v,2))) := by simp only [interface,← h0,← h1,← h2]
  constructor
  · intro hx
    have H : interface r (extFlags L m v) (intFlags L m v) = blockPrice r m v := by linarith
    refine ⟨b.mp (H.trans hx),?_⟩
    rw [eqInt,blockPrice] at H
    intro j
    apply (low j).2.mp
    have hL₀ := (low 0).1
    have hL₁ := (low 1).1
    have hL₂ := (low 2).1
    fin_cases j
    · change localPrice r (m (v,0)) = localMin r (flags (m (v,0))); linarith
    · change localPrice r (m (v,1)) = localMin r (flags (m (v,1))); linarith
    · change localPrice r (m (v,2)) = localMin r (flags (m (v,2))); linarith
  · rintro ⟨hi,hl⟩
    rw [← b.mpr hi,eqInt,blockPrice,(low 0).2.mpr (hl 0),(low 1).2.mpr (hl 1),
      (low 2).2.mpr (hl 2)]

#print axioms block_flags
#print axioms block_lower_tight

end
end TIR2.V81.Triangle
