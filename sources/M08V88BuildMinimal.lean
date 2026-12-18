import M08V88BuildLocal

namespace TIR2.V88.Separators

open TIR2.V57.Geometry TIR2.Amigo05.V70
variable {V I : Type*}
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} {L : SideLabels M}
variable (N : Numbering (adj := adj))

def OpenCoh (A : V → V → Prop) (m : V → Mask) : Prop :=
  ∀ v w j k, N.nbr v j = w → N.nbr w k = v → A v w →
    flagAt (m v) j = flagAt (m w) k

/-- Literal relation minimality: every nonempty proper subcolumn fails
XOR on some enabled physical edge. Ports deleted from A are not tested. -/
def MinimalOpen (A : V → V → Prop) (m : V → Mask) : Prop :=
  OpenCoh N A m ∧ (∃ v, m v ≠ zeroMask) ∧
  ∀ z, (∀ v, subMask (z v) (m v)) → OpenCoh N A z →
    (∃ v, z v ≠ zeroMask) → z = m

@[simp] theorem zero_no_flag (j : Fin 3) : flagAt zeroMask j = false := by
  fin_cases j <;> decide

theorem piece_coh (A : V → V → Prop) (b : I → Bool) : OpenCoh N A (pieceMask N L b) := by
  intro v w j k h₁ h₂ _
  apply Bool.eq_iff_iff.mpr
  rw [pieceMask_flag,pieceMask_flag]
  constructor
  · rintro ⟨x,y,hx,hy,hxb,hyb⟩
    exact ⟨y,x,hy.trans h₁,hx.trans h₂.symm,hyb,hxb⟩
  · rintro ⟨x,y,hx,hy,hxb,hyb⟩
    exact ⟨y,x,hy.trans h₂,hx.trans h₁.symm,hyb,hxb⟩

theorem piece_nonzero (N : Numbering (adj := adj)) (irrefl : Irreflexive adj)
    (sym : Symmetric adj) (x : Copy L) :
    pieceMask N L x.bits x.orig ≠ zeroMask := by
  classical
  have hh : ∃ j, colAt N x j := by
    by_cases h : ∃ i, Endpoint M i x.orig
    · obtain ⟨i,hi⟩ := h
      obtain ⟨p,a,b,_,_,_,hc,_,_,_⟩ := colAt_endpoint N irrefl sym x i hi
      exact ⟨p,(hc p).mpr (.inl rfl)⟩
    · push_neg at h
      exact ⟨0,colAt_unselected N x h 0⟩
  obtain ⟨j,hj⟩ := hh
  obtain ⟨y,hy,hxy⟩ := (goodAt_iff L x _).mp hj
  have hf := (pieceMask_flag N x.bits x.orig j).mpr ⟨x,y,rfl,hy,rfl,hxy⟩
  intro he
  rw [he,zero_no_flag] at hf
  contradiction

theorem piece_minimal_open [Fintype I] (irrefl : Irreflexive adj) (sym : Symmetric adj)
    {A : V → V → Prop} (hq : ∀ i, A (M.left i) (M.right i) ∧ A (M.right i) (M.left i))
    (hconn : ∀ u v, Relation.ReflTransGen (fun x y => adj x y ∧ A x y) u v)
    (x : Copy L) : MinimalOpen N A (pieceMask N L x.bits) := by
  classical
  let b := x.bits
  refine ⟨piece_coh N A b,⟨x.orig,piece_nonzero N irrefl sym x⟩,?_⟩
  intro z hz hcoh hzne
  obtain ⟨v,hv⟩ := hzne
  have hex : ∃ c : Copy L, c.orig = v ∧ c.bits = b := by
    by_contra hn
    have H := hz v
    rw [pieceMask_absent N b v hn] at H
    exact hv (sub_zero_eq _ H)
  obtain ⟨start,rfl,hb⟩ := hex
  have hf : z start.orig = pieceMask N L b start.orig :=
    (pieceMask_one_point N irrefl sym hb _ (hz _)).resolve_left hv
  have stable {p q : Copy L} (hp : p.bits = b) (he : boundedCore L A p q)
      (hzp : z p.orig = pieceMask N L b p.orig) :
      z q.orig = pieceMask N L b q.orig := by
    have hbq : q.bits = b := he.1.2.symm.trans hp
    apply (pieceMask_one_point N irrefl sym hbq _ (hz _)).resolve_left
    intro hzq
    obtain ⟨j,hj⟩ := (N.adjNbr p.orig q.orig).mp he.1.1
    obtain ⟨k,hk⟩ := (N.adjNbr q.orig p.orig).mp (sym he.1.1)
    have h₁ := (pieceMask_flag N b p.orig j).mpr ⟨p,q,rfl,hj.symm,hp,hbq⟩
    have h₂ := hcoh p.orig q.orig j k hj hk he.2
    rw [hzp,hzq,h₁,zero_no_flag] at h₂
    contradiction
  funext w
  by_cases hw : ∃ y : Copy L, y.orig = w ∧ y.bits = b
  · obtain ⟨w,rfl,hw⟩ := hw
    have hr := (core_reach_iff_bits L sym hq hconn start w).mpr (hb.trans hw.symm)
    clear hw
    have hprop : w.bits = b ∧ z w.orig = pieceMask N L b w.orig := by
      induction hr with
      | refl => exact ⟨hb,hf⟩
      | tail _ he ih => exact ⟨he.1.2.symm.trans ih.1,stable ih.1 he ih.2⟩
    exact hprop.2
  · have hs := hz w
    rw [pieceMask_absent N b w hw] at hs ⊢
    exact sub_zero_eq _ hs

/-- Opening the two ports preserves literal minimality of every component
column, even with no cut3 hypothesis on the biconnected original closure. -/
theorem piece_minimal_after_open [Fintype I] (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (x : Copy L) :
    MinimalOpen N (Enabled s t) (pieceMask N L x.bits) := by
  have ha (i : I) : Enabled s t (M.left i) (M.right i) ∧ Enabled s t (M.right i) (M.left i) := by
    constructor
    · intro h
      exact hopen i (h.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.2.symm,h.1.symm⟩))
    · intro h
      exact hopen i (h.elim (fun h => .inr ⟨h.1.symm,h.2.symm⟩) (fun h => .inl ⟨h.2.symm,h.1.symm⟩))
  exact piece_minimal_open N irrefl sym ha (base_open_connected sym irrefl cub bc hs) x

#print axioms piece_minimal_open
#print axioms piece_minimal_after_open
end TIR2.V88.Separators
