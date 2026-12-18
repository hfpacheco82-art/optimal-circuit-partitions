import M06BridgeFace
import M05V70Unique

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72

namespace M06.Bridge

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {G : Network V E} (L : Labelling G)

theorem synthesis_univ_stars :
    synthesis L (inside G (Finset.univ : Finset V)) = fun _ => starMask := by
  funext v
  simp [allEdgesInside,synthesis,buildMask]

theorem literal_optimum_support_of_geometry (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hf : LPFeasible m z)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q)
    (hu : eligible G Finset.univ)
    (hunit : (∑ v,q v) = 1) (hopt : (∑ c,z c) = (Fintype.card V:ℝ) + 1)
    (rigid : ∀ D : OptimalData G (fun v => (q v : ℝ)),
      (∀ u i v j, D.sels u i = D.sels v j → (D.localFace u).T i = (D.localFace v).T j) → Canonical G D) :
    ∀ c, 0 < z c → (∃ v, m c = singleTrio v) ∨ (m c = fun _ => starMask) := by
  classical
  obtain ⟨tags,ht⟩ := encoding_exists L m z q hmin hf hq hb hunit hopt
  let w : Kind V E → ℝ := pushTags tags z
  have hw := (pushTags_feasible L tags m z hf (fun c hc => (ht c hc).1)).1
  have hpos (c : C) (hc : 0 < z c) : 0 < w (tags c) := by
    refine hc.trans_le ?_
    have hh := Finset.single_le_sum (f := fun b => if tags b = tags c then z b else 0)
      (fun b (_ : b ∈ Finset.univ) => by dsimp only; split <;> simp [hf.1]) (Finset.mem_univ c)
    simpa [w,pushTags] using hh
  have hs (S : Finset V) (hs : 0 < w (.inr (.inr S))) :
      eligible G S ∧ cost G (fun v => (q v:ℝ)) S = 6 := by
    by_contra hn
    have H (c : C) (_ : c ∈ Finset.univ) :
        (if tags c = .inr (.inr S) then z c else 0) ≤ 0 := by
      split
      · rename_i h
        by_contra hc
        exact hn ((ht c (lt_of_not_ge hc)).2 S h)
      · exact le_rfl
    exact (not_le_of_gt hs) (Finset.sum_nonpos H)
  have hflags (v : V) (i : Fin 3) : flagMass (encodeMask L) w v i = flagMass m z v i := by
    unfold flagMass
    rw [show w = pushTags tags z from rfl,pushTags_reads]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : 0 < z c
    · rw [(ht c hc).1]
    · have hzz : z c = 0 := le_antisymm (le_of_not_gt hc) (hf.1 c)
      simp [hzz]
  have hc := (literal_complementarity L m z q hmin hf hq hb hunit hopt).1
  obtain ⟨D,hl,hd,hx,hsup,hconsistent,hflag⟩ := extract_face L w (fun v => (q v:ℝ)) hu hw hs
    (by intro v i; rw [hflags]; exact hc v i)
  have hcan := rigid D hconsistent
  intro c hc
  have hp := hpos c hc
  have he := (ht c hc).1
  rcases H : tags c with v | e | S
  · exact Or.inl ⟨v,by simpa [H,encodeMask] using he⟩
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [G.loopless e]; decide)
    obtain ⟨i,hi⟩ := port_onto L v e ((mem_ports G v e).mpr hv)
    have hzero := (hcan.1 v).2 i |>.1
    rw [hd,hi] at hzero
    rw [H,hzero] at hp
    exact (lt_irrefl _ hp).elim
  · have hS : S = Finset.univ := by
      by_contra hProper
      have hp' : 0 < w (.inr (.inr S)) := by simpa [H] using hp
      have hh := hcan.2.2 S (hsup S hp') hProper
      rw [hx] at hh
      linarith
    right
    rw [he,H,hS,encodeMask,synthesis_univ_stars]

theorem literal_unique_optimum_of_geometry [Nonempty V]
    (m : C → V → Mask) (z : C → ℝ) (q : V → ℚ)
    (hmin : ∀ c, minimal L (m c)) (hinj : Function.Injective m) (hf : LPFeasible m z)
    (hq : ∀ v, 0≤q v ∧ q v≤1/6) (hb : geomBudget G q) (hu : eligible G Finset.univ)
    (hunit : (∑ v,q v) = 1) (hopt : (∑ c,z c) = (Fintype.card V:ℝ) + 1)
    (rigid : ∀ D : OptimalData G (fun v => (q v : ℝ)),
      (∀ u i v j, D.sels u i = D.sels v j → (D.localFace u).T i = (D.localFace v).T j) → Canonical G D)
    (part : Option V ↪ C) (hpart : ∀ a, m (part a) = partitionCols a) :
    (∀ c ∈ Set.range part, z c = 1) ∧ (∀ c ∉ Set.range part, z c = 0) := by
  classical
  have hh (c : C) (hc : 0<z c) : c ∈ Set.range part := by
    rcases literal_optimum_support_of_geometry L m z q hmin hf hq hb hu hunit hopt rigid c hc with ⟨v,hv⟩|hs
    · exact ⟨some v,hinj (by rw [hpart,hv]; rfl)⟩
    · exact ⟨none,hinj (by rw [hpart,hs]; rfl)⟩
  constructor
  · intro c hc
    obtain ⟨a,rfl⟩ := hc
    obtain ⟨p,hp⟩ := owner_every_part a
    have hd := hf.2.1 p
    have hmem : p ∈ pointColumn m (part a) := by simp [pointColumn,hpart,partition_owns,hp]
    rw [Finset.sum_eq_single (part a)] at hd
    · simpa [hmem] using hd
    · intro b _ hba
      by_cases hb : 0 < z b
      · obtain ⟨a',rfl⟩ := hh b hb
        have hN : p ∉ pointColumn m (part a') := by
          intro h
          have HE : owner p = a' := by simpa [pointColumn,hpart,partition_owns] using h
          exact hba (by rw [← HE,hp])
        simp [hN]
      · have hb' : z b = 0 := by linarith [hf.1 b]
        simp [hb']
    · simp
  · intro c hc
    by_cases hz : 0 < z c
    · exact (hc (hh c hz)).elim
    · linarith [hf.1 c]

end M06.Bridge
