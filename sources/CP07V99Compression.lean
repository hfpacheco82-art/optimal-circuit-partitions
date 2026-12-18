import M06BridgeSyndrome
import Mathlib.Tactic

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G) (S : Finset V)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

abbrev OutsidePoint (S : Finset V) := {v : V // v ∉ S}
def extAdj (G : Network V E) (S : Finset V) (x y : OutsidePoint S) : Prop :=
  Incident G x.val y.val
abbrev Components (G : Network V E) (S : Finset V) := Quot (extAdj G S)

def starMask (b : Bool) : Mask := (false,false,false,b)
def OnlyStars (S : Finset V) (m : V → Mask) : Prop :=
  ∀ v, v ∉ S → m v = starMask (m v).2.2.2

theorem flagAt_starMask (b : Bool) (p : Fin 3) : flagAt (starMask b) p = b := by
  cases b <;> fin_cases p <;> decide

theorem mem_localActive_flag (m : V → Mask) (v : V) (p : Fin 3) :
    L.port v p ∈ localActive L m v ↔ flagAt (m v) p = true := by
  simp [localActive,(L.port v).injective.eq_iff]

theorem exterior_equal (m : V → Mask) (hc : coherent L m) (hs : OnlyStars S m)
    (x y : OutsidePoint S) (h : extAdj G S x y) : (m x.val).2.2.2 = (m y.val).2.2.2 := by
  obtain ⟨e,he,hf⟩ := h
  obtain ⟨p,hp⟩ := port_onto L x.val e ((mem_ports G x.val e).2 he)
  obtain ⟨q,hq⟩ := port_onto L y.val e ((mem_ports G y.val e).2 hf)
  have heq := hc e x.val he y.val hf
  have hx : e ∈ localActive L m x.val ↔ (m x.val).2.2.2 = true := by
    rw [← hp,mem_localActive_flag,hs x.val x.property,flagAt_starMask]; rfl
  have hy : e ∈ localActive L m y.val ↔ (m y.val).2.2.2 = true := by
    rw [← hq,mem_localActive_flag,hs y.val y.property,flagAt_starMask]; rfl
  exact Bool.eq_iff_iff.mpr (hx.symm.trans (heq.trans hy))

abbrev CompressedData := ({v : V // v ∈ S} → Mask) × (Components G S → Bool)
abbrev OriginalRelations := {m : V → Mask // coherent L m ∧ OnlyStars S m}

def reconstruct (d : CompressedData (G := G) S) (v : V) : Mask :=
  if hv : v ∈ S then d.1 ⟨v,hv⟩ else starMask (d.2 (Quot.mk _ ⟨v,hv⟩))

theorem reconstruct_onlyStars (d : CompressedData (G := G) S) :
    OnlyStars S (reconstruct S d) := by
  intro v hv; simp [reconstruct,hv,starMask]

def touchedCoherent (d : CompressedData (G := G) S) : Prop :=
  ∀ e : E, (∃ z, z ∈ S ∧ z ∈ G.ends e) →
    ∀ x ∈ G.ends e, ∀ y ∈ G.ends e,
      e ∈ localActive L (reconstruct S d) x ↔ e ∈ localActive L (reconstruct S d) y

theorem reconstruct_coherent_iff (d : CompressedData (G := G) S) :
    coherent L (reconstruct S d) ↔ touchedCoherent L S d := by
  constructor
  · intro h e _; exact h e
  · intro h e x hx y hy
    by_cases H : ∃ z, z ∈ S ∧ z ∈ G.ends e
    · exact h e H x hx y hy
    have Hx : x ∉ S := fun h' => H ⟨x,h',hx⟩
    have Hy : y ∉ S := fun h' => H ⟨y,h',hy⟩
    obtain ⟨p,hp⟩ := port_onto L x e ((mem_ports G x e).2 hx)
    obtain ⟨q,hq⟩ := port_onto L y e ((mem_ports G y e).2 hy)
    have hc : Quot.mk (extAdj G S) ⟨x,Hx⟩ = Quot.mk _ ⟨y,Hy⟩ :=
      Quot.sound ⟨e,hx,hy⟩
    have X : e ∈ localActive L (reconstruct S d) x ↔ d.2 (Quot.mk _ ⟨x,Hx⟩) = true := by
      rw [← hp,mem_localActive_flag,reconstruct,dif_neg Hx,flagAt_starMask]
    have Y : e ∈ localActive L (reconstruct S d) y ↔ d.2 (Quot.mk _ ⟨y,Hy⟩) = true := by
      rw [← hq,mem_localActive_flag,reconstruct,dif_neg Hy,flagAt_starMask]
    rw [X,Y,hc]

def compress (m : OriginalRelations L S) : CompressedData (G := G) S :=
  (fun v => m.val v, Quot.lift (fun x : OutsidePoint S => (m.val x.val).2.2.2)
    (fun x y h => exterior_equal L S m.val m.property.1 m.property.2 x y h))

theorem reconstruct_compress (m : OriginalRelations L S) : reconstruct S (compress L S m) = m.val := by
  funext v
  by_cases hv : v ∈ S
  · simp [reconstruct,hv,compress]
  · simpa [reconstruct,hv,compress] using (m.property.2 v hv).symm

theorem compress_reconstruct
    (d : CompressedData (G := G) S) (h : touchedCoherent L S d) :
    compress L S ⟨reconstruct S d, (reconstruct_coherent_iff L S d).mpr h, reconstruct_onlyStars S d⟩ = d := by
  apply Prod.ext
  · funext v; simp [reconstruct,compress,v.property]
  · funext c; refine Quot.inductionOn c ?_
    intro x; simp [reconstruct,compress,x.property,starMask]

/-- Every exterior component contributes one bit. This is a genuine relation bijection,
not a rank-only assertion. Coordinates for exterior edges are identities after compression. -/
def relationEquiv : OriginalRelations L S ≃
    {d : CompressedData (G := G) S // touchedCoherent L S d} where
  toFun m := by
    refine ⟨compress L S m, (reconstruct_coherent_iff L S (compress L S m)).mp ?_⟩
    exact (reconstruct_compress L S m).symm ▸ m.property.1
  invFun d := ⟨reconstruct S d.val, (reconstruct_coherent_iff L S d.val).mpr d.property,
    reconstruct_onlyStars S d.val⟩
  left_inv m := by
    apply Subtype.ext
    exact reconstruct_compress L S m
  right_inv d := by
    apply Subtype.ext
    exact compress_reconstruct L S d.val d.property

def dataLE (d e : CompressedData (G := G) S) : Prop :=
  (∀ v, subMask (d.1 v) (e.1 v)) ∧ ∀ c, d.2 c = true → e.2 c = true

theorem reconstruct_order (d e : CompressedData (G := G) S) :
    (∀ v, subMask (reconstruct S d v) (reconstruct S e v)) ↔ dataLE S d e := by
  constructor
  · intro h
    refine ⟨fun v => ?_, fun c => ?_⟩
    · simpa [reconstruct,v.property] using h v.val
    · refine Quot.inductionOn c ?_
      intro x
      have hh := h x.val
      simpa [reconstruct,x.property,starMask,subMask] using hh
  · rintro ⟨A,B⟩ v
    by_cases hv : v ∈ S
    · simpa [reconstruct,hv] using A ⟨v,hv⟩
    · simpa [reconstruct,hv,starMask,subMask] using B (Quot.mk (extAdj G S) ⟨v,hv⟩)

def dataZero : CompressedData (G := G) S := (fun _ => zeroMask, fun _ => false)

theorem reconstruct_nonempty (d : CompressedData (G := G) S) :
    (∃ v, reconstruct S d v ≠ zeroMask) ↔ d ≠ dataZero S := by
  constructor
  · intro h hd
    subst d
    obtain ⟨v,hv⟩ := h
    apply hv
    by_cases H : v ∈ S <;> simp [reconstruct,dataZero,H,starMask,zeroMask]
  · intro h
    by_contra hn
    simp only [not_exists,not_not] at hn
    apply h
    apply Prod.ext
    · funext v
      simpa [reconstruct,v.property,dataZero] using hn v.val
    · funext c
      refine Quot.inductionOn c ?_
      intro x
      have H := congrArg (fun m : Mask => m.2.2.2) (hn x.val)
      simpa [reconstruct,x.property,starMask,zeroMask,dataZero] using H

theorem literal_compressed_iff (d : CompressedData (G := G) S) :
    IsLiteralCircuit L (toPointSet (reconstruct S d)) ↔
      touchedCoherent L S d ∧ d ≠ dataZero S ∧
        ∀ e : CompressedData (G := G) S, dataLE S e d → touchedCoherent L S e →
          e ≠ dataZero S → e = d := by
  rw [literalCircuit_iff_minimal]
  unfold minimal
  rw [reconstruct_coherent_iff,reconstruct_nonempty]
  constructor
  · rintro ⟨dco,dnz,h⟩
    refine ⟨dco,dnz,fun e he hc hn => ?_⟩
    have eqR := h (reconstruct S e) ((reconstruct_order S e d).mpr he)
      ((reconstruct_coherent_iff L S e).mpr hc) ((reconstruct_nonempty S e).mpr hn)
    exact congrArg Subtype.val ((relationEquiv L S).symm.injective (Subtype.ext eqR) :
      (⟨e,hc⟩ : {d : CompressedData (G := G) S // touchedCoherent L S d}) = ⟨d,dco⟩)
  · rintro ⟨dco,dnz,h⟩
    refine ⟨dco,dnz,fun m hm hc hn => ?_⟩
    have only : OnlyStars S m := by
      intro v hv
      have HH := hm v
      rw [reconstruct,dif_neg hv] at HH
      have h₁ := HH.1
      have h₂ := HH.2.1
      have h₃ := HH.2.2.1
      have a : (m v).1 = false := by simpa [starMask] using h₁
      have b : (m v).2.1 = false := by simpa [starMask] using h₂
      have c : (m v).2.2.1 = false := by simpa [starMask] using h₃
      exact Prod.ext a (Prod.ext b (Prod.ext c rfl))
    let r : OriginalRelations L S := ⟨m,hc,only⟩
    let e := compress L S r
    have her : reconstruct S e = m := reconstruct_compress L S r
    have he := h e ((reconstruct_order S e d).1 (her.symm ▸ hm))
      ((reconstruct_coherent_iff L S e).1 (her.symm ▸ hc))
      ((reconstruct_nonempty S e).1 (her.symm ▸ hn))
    rw [← her,he]

end TIR2.CP07.V99
