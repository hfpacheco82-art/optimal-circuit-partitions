import M06BridgeColumns
import M06BridgeBudget
import M05V72PointDegrees
import M05V72Rigidity

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72

namespace M06.Bridge

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {G : Network V E} (L : Labelling G)

theorem port_mem (v : V) (i : Fin 3) : L.port v i ∈ ports G v := by
  rw [← L.onboard]; exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem port_onto (v : V) (e : E) (he : e ∈ ports G v) :
    ∃ i, L.port v i = e := by
  rw [← L.onboard] at he
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp he
  exact ⟨i,hi⟩

theorem synth_flag (F : Finset E) (v : V) (i : Fin 3) :
    flagAt (synthesis L F v) i = decide (L.port v i ∈ F) := by
  fin_cases i <;> simp [synthesis,flagAt,buildFlags]

theorem synth_corner_of_min_degree (F : Finset E) (v : V) (i : Fin 3)
    (hdeg : 2 ≤ subdegree G F v) :
    selected (synthesis L F v) (Fin.castLE (by decide : 3 ≤ 4) i) =
      !decide (L.port v i ∈ F) := by
  have H (a b c : Bool) (j : Fin 3) (hd : 2 ≤ t (buildMask a b c)) :
      selected (buildMask a b c) (Fin.castLE (by decide : 3 ≤ 4) j) =
        !(if j = 0 then a else if j = 1 then b else c) := by
    fin_cases j <;> cases a <;> cases b <;> cases c <;>
      (first | rfl | exact False.elim (by contradiction))
  have hi : decide (L.port v i ∈ F) =
      (if i=0 then decide (L.port v 0 ∈ F) else if i=1 then decide (L.port v 1 ∈ F)
        else decide (L.port v 2 ∈ F)) := by
    fin_cases i <;> rfl
  rw [← synthesis_degree L] at hdeg
  rw [hi]
  exact H _ _ _ i hdeg

theorem synth_star_of_min_degree (F : Finset E) (v : V)
    (hdeg : 2 ≤ subdegree G F v) :
    selected (synthesis L F v) 3 =
      (decide (L.port v 0 ∈ F) && decide (L.port v 1 ∈ F) && decide (L.port v 2 ∈ F)) := by
  rw [← synthesis_degree L] at hdeg
  unfold synthesis at hdeg ⊢
  generalize ha : decide (L.port v 0 ∈ F) = a at hdeg ⊢
  generalize hb : decide (L.port v 1 ∈ F) = b at hdeg ⊢
  generalize hc : decide (L.port v 2 ∈ F) = c at hdeg ⊢
  cases a <;> cases b <;> cases c <;>
    (first | rfl | exact False.elim (by contradiction))

theorem synth_corner_single (e : E) (v : V) (i : Fin 3) :
    selected (synthesis L {e} v) (Fin.castLE (by decide : 3 ≤ 4) i) =
      decide (L.port v i = e) := by
  let a := (L.port v) 0
  let b := (L.port v) 1
  let c := (L.port v) 2
  have ab : a ≠ b := fun he => (by decide : (0 : Fin 3) ≠ 1) ((L.port v).injective he)
  have ac : a ≠ c := fun he => (by decide : (0 : Fin 3) ≠ 2) ((L.port v).injective he)
  have bc : b ≠ c := fun he => (by decide : (1 : Fin 3) ≠ 2) ((L.port v).injective he)
  have H (i : Fin 3) : (L.port v) i = e ↔ (if i=0 then a else if i=1 then b else c) = e := by
    fin_cases i <;> rfl
  by_cases ha : a = e <;> by_cases hb : b = e <;> by_cases hc : c = e
  all_goals try (exfalso; first | exact ab (ha.trans hb.symm) | exact ac (ha.trans hc.symm) | exact bc (hb.trans hc.symm))
  all_goals {
    unfold synthesis
    fin_cases i <;> change _ = _ <;>
      simp only [Finset.mem_singleton] <;> change
        selected (buildMask (decide (a=e)) (decide (b=e)) (decide (c=e))) _ = _
    all_goals first | change _ = decide (a=e) | change _ = decide (b=e) | change _ = decide (c=e)
    all_goals simp only [ha,hb,hc,decide_true,decide_false]; rfl }

end M06.Bridge

namespace M06.Bridge
variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {G : Network V E} (L : Labelling G)

abbrev Kind (V E : Type*) := V ⊕ (E ⊕ Finset V)

def encodeMask (j : Kind V E) : V → Mask :=
  match j with
  | .inl v => singleTrio v
  | .inr (.inl e) => synthesis L {e}
  | .inr (.inr S) => synthesis L (inside G S)

theorem encoding_exists (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hf : LPFeasible m z)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q)
    (hunit : (∑ v,q v) = 1) (hopt : (∑ c,z c) = (Fintype.card V:ℝ) + 1) :
    ∃ tags : C → Kind V E, ∀ c, 0 < z c → m c = encodeMask L (tags c) ∧
      ∀ S, tags c = .inr (.inr S) → eligible G S ∧ cost G (fun v => (q v:ℝ)) S = 6 := by
  classical
  have ht := (literal_complementarity L m z q hmin hf hq hb hunit hopt).2
  have H (c : C) : ∃ t : Kind V E, 0 < z c → m c = encodeMask L t ∧
      ∀ S, t = .inr (.inr S) → eligible G S ∧ cost G (fun v => (q v:ℝ)) S = 6 := by
    by_cases hz : 0 < z c
    · obtain ⟨v,hv⟩ | ⟨e,he⟩ | ⟨S,hS,hp,hEq⟩ :=
        tight_column_dichotomy L q (fun v => (hq v).1) hb (m c) (hmin c) (ht c hz)
      · exact ⟨.inl v,fun _ => ⟨hv,by simp⟩⟩
      · exact ⟨.inr (.inl e),fun _ => ⟨he,by simp⟩⟩
      · refine ⟨.inr (.inr S),fun _ => ⟨hEq,?_⟩⟩
        intro T hT
        obtain rfl : S = T := by simpa using hT
        refine ⟨hS,?_⟩
        have hcast : (((∑ v ∈ S,q v) + ((cut G S).card:ℚ)/6 : ℚ):ℝ) = ((1:ℚ):ℝ) :=
          congrArg (fun x : ℚ => (x:ℝ)) hp
        push_cast at hcast
        unfold cost
        linarith
    · exact ⟨.inr (.inr ∅),fun hh => (hz hh).elim⟩
  choose t ht using H
  exact ⟨t,ht⟩

noncomputable def pushTags (tag : C → Kind V E) (z : C → ℝ) (t : Kind V E) : ℝ :=
  ∑ c, if tag c = t then z c else 0

theorem pushTags_reads (tag : C → Kind V E) (z : C → ℝ) (h : Kind V E → ℝ) :
    ∑ t, pushTags tag z t * h t = ∑ c, z c * h (tag c) := by
  classical
  unfold pushTags
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_eq_single (tag c)]
  · simp
  · intro j hj hne
    simp [Ne.symm hne]
  · simp

theorem pushTags_feasible (tag : C → Kind V E) (m : C → V → Mask) (z : C → ℝ)
    (hf : LPFeasible m z) (hp : ∀ c, 0 < z c → m c = encodeMask L (tag c)) :
    LPFeasible (encodeMask L) (pushTags tag z) ∧ (∑ t,pushTags tag z t) = ∑ c,z c := by
  classical
  have read (g : (V → Mask) → ℝ) :
      ∑ t, pushTags tag z t * g (encodeMask L t) = ∑ c, z c * g (m c) := by
    rw [pushTags_reads]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hz : 0 < z c
    · rw [hp c hz]
    · have hzz : z c = 0 := le_antisymm (le_of_not_gt hz) (hf.1 c)
      simp [hzz]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t
    apply Finset.sum_nonneg
    intro c hc
    split <;> simp [hf.1 c]
  · intro p
    have H := read (fun u => if selected (u p.1) p.2 then 1 else 0)
    simpa [pointColumn] using H.trans (by simpa [pointColumn] using hf.2.1 p)
  · intro H hH
    have hh := read (fun u => if Odd (H ∩ pointColumn (fun _ : Unit => u) Unit.unit).card then 1 else 0)
    have h₀ (u : Kind V E) : pointColumn (fun _ : Unit => encodeMask L u) Unit.unit = pointColumn (encodeMask L) u := rfl
    have h₁ (u : C) : pointColumn (fun _ : Unit => m u) Unit.unit = pointColumn m u := rfl
    simp only [h₀,h₁] at hh
    rw [hh]
    exact hf.2.2 H hH
  · simpa using read (fun _ => 1)

end M06.Bridge
