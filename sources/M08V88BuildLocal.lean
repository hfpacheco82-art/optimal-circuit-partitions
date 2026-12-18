import M08V88GraphOpen
import M05V70Synthesis

namespace TIR2.V88.Separators

variable {V I : Type*}
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} (L : SideLabels M)

def goodAt (x : Copy L) (v : V) : Prop :=
  ∀ i, ¬ Endpoint M i v → x.bits i = L.side i v

theorem goodAt_iff (x : Copy L) (v : V) :
    goodAt L x v ↔ ∃ y : Copy L, y.orig = v ∧ y.bits = x.bits := by
  constructor
  · intro h
    exact ⟨copyAt L v x.bits h,rfl,rfl⟩
  · rintro ⟨y,rfl,hy⟩
    unfold goodAt
    rw [← hy]
    exact y.fixed

theorem goodAt_unselected (x : Copy L) (h : ∀ i, ¬ Endpoint M i x.orig)
    {v : V} (ha : adj x.orig v) : goodAt L x v := by
  intro i hv
  exact (x.fixed i (h i)).trans (L.same i x.orig v (h i) hv ha)

theorem goodAt_endpoint (x : Copy L) (i : I) (hx : Endpoint M i x.orig)
    {v : V} (ha : adj x.orig v) :
    goodAt L x v ↔ (Endpoint M i v ∨ x.bits i = L.side i v) := by
  classical
  constructor
  · intro h
    by_cases hv : Endpoint M i v
    · exact .inl hv
    · exact .inr (h i hv)
  · intro h j hj
    by_cases hji : j = i
    · subst j
      exact h.resolve_left hj
    · have hnx : ¬ Endpoint M j x.orig := fun h' => hji (M.disjoint j i x.orig h' hx)
      exact (x.fixed j hnx).trans (L.same j x.orig v hnx hj ha)

def OnEdge (s t : V) (x : Copy L) (i : Fin 3)
    (nbr : V → Fin 3 → V) : Prop := nbr x.orig i = s ∧ x.orig = t ∨ nbr x.orig i = t ∧ x.orig = s

structure Numbering where
  nbr : V → Fin 3 → V
  inject : ∀ v, Function.Injective (nbr v)
  adjNbr : ∀ v w, adj v w ↔ ∃ j, nbr v j = w

variable {L} (N : Numbering (adj := adj))

def colAt (x : Copy L) (j : Fin 3) : Prop := goodAt L x (N.nbr x.orig j)

theorem adjPort (x : V) (j : Fin 3) : adj x (N.nbr x j) :=
  (N.adjNbr x _).mpr ⟨j,rfl⟩

theorem colAt_unselected (x : Copy L) (h : ∀ i, ¬ Endpoint M i x.orig) :
    ∀ j, colAt N x j := fun j => goodAt_unselected L x h (adjPort N _ j)

theorem colAt_endpoint (irrefl : Irreflexive adj) (sym : Symmetric adj)
    (x : Copy L) (i : I) (hx : Endpoint M i x.orig) :
    ∃ p a b : Fin 3, p ≠ a ∧ p ≠ b ∧ a ≠ b ∧
      (∀ j, colAt N x j ↔ j = p ∨ j = a) ∧
      Endpoint M i (N.nbr x.orig p) ∧
      ¬ Endpoint M i (N.nbr x.orig a) ∧ ¬ Endpoint M i (N.nbr x.orig b) := by
  classical
  obtain ⟨v,hv,vone⟩ := L.port i x.orig hx (x.bits i)
  obtain ⟨w,hw,wother⟩ := L.port i x.orig hx (! x.bits i)
  have he (v : V) (h : adj x.orig v) (ep : Endpoint M i v) :
      ∃ u, Endpoint M i u ∧ adj x.orig u ∧ ∀ z, Endpoint M i z → adj x.orig z → z = u := by
    refine ⟨v,ep,h,?_⟩
    intro z hz hza
    rcases hx with hx'|hx' <;> rcases ep with h₁|h₁ <;> rcases hz with h₂|h₂
    · exact (irrefl x.orig (h₁.trans hx'.symm ▸ h)).elim
    · exact (irrefl x.orig (h₁.trans hx'.symm ▸ h)).elim
    · exact (irrefl x.orig (h₂.trans hx'.symm ▸ hza)).elim
    · exact h₂.trans h₁.symm
    · exact h₂.trans h₁.symm
    · exact (irrefl x.orig (h₂.trans hx'.symm ▸ hza)).elim
    · exact (irrefl x.orig (h₁.trans hx'.symm ▸ h)).elim
    · exact (irrefl x.orig (h₁.trans hx'.symm ▸ h)).elim
  have hex : ∃ u, Endpoint M i u ∧ adj x.orig u ∧ ∀ z, Endpoint M i z → adj x.orig z → z = u := by
    rcases hx with hh|hh
    · exact he _ (hh ▸ (M.edge i).1) (.inr rfl)
    · exact he _ (hh ▸ sym (M.edge i).1) (.inl rfl)
  obtain ⟨u,hu,hau,uone⟩ := hex
  obtain ⟨p,hp⟩ := (N.adjNbr _ _).mp hau
  obtain ⟨a,ha⟩ := (N.adjNbr _ _).mp hv.2.1
  obtain ⟨b,hb⟩ := (N.adjNbr _ _).mp hw.2.1
  have npa : p ≠ a := fun e => hv.1 ((ha.symm.trans (e ▸ hp)) ▸ hu)
  have npb : p ≠ b := fun e => hw.1 ((hb.symm.trans (e ▸ hp)) ▸ hu)
  have nab : a ≠ b := by
    intro e
    have eq : v = w := ha.symm.trans (e.symm ▸ hb)
    have h := hv.2.2.symm.trans (eq ▸ hw.2.2)
    cases h' : x.bits i <;> simp [h'] at h
  refine ⟨p,a,b,npa,npb,nab,?_,hp.symm ▸ hu,ha.symm ▸ hv.1,hb.symm ▸ hw.1⟩
  intro j
  rw [colAt,goodAt_endpoint L x i hx (adjPort N _ j)]
  constructor
  · rintro (he'|hb')
    · exact .inl (N.inject _ ((uone _ he' (adjPort N _ j)).trans hp.symm))
    · by_cases he' : Endpoint M i (N.nbr x.orig j)
      · exact .inl (N.inject _ ((uone _ he' (adjPort N _ j)).trans hp.symm))
      · exact .inr (N.inject _ ((vone _ ⟨he',adjPort N _ j,hb'.symm⟩).trans ha.symm))
  · rintro (rfl|rfl)
    · exact .inl (hp.symm ▸ hu)
    · exact .inr (ha.symm ▸ hv.2.2.symm)

open TIR2.V57.Geometry TIR2.Amigo05.V70

noncomputable def pieceMask (L : SideLabels M) (b : I → Bool) (v : V) : Mask := by
  classical
  exact if h : ∃ x : Copy L, x.orig = v ∧ x.bits = b then
    buildMask (decide (colAt N (Classical.choose h) 0))
      (decide (colAt N (Classical.choose h) 1)) (decide (colAt N (Classical.choose h) 2))
    else zeroMask

theorem pieceMask_present (b : I → Bool) (x : Copy L) (hx : x.bits = b) :
    pieceMask N L b x.orig =
      buildMask (by classical exact decide (colAt N x 0))
        (by classical exact decide (colAt N x 1)) (by classical exact decide (colAt N x 2)) := by
  classical
  have e : ∃ z : Copy L, z.orig = x.orig ∧ z.bits = b := ⟨x,rfl,hx⟩
  have ce : Classical.choose e = x := Copy.ext' L (Classical.choose_spec e).1
    ((Classical.choose_spec e).2.trans hx.symm)
  simp [pieceMask,e,ce]

theorem pieceMask_absent (b : I → Bool) (v : V)
    (hv : ¬ ∃ x : Copy L, x.orig = v ∧ x.bits = b) :
    pieceMask N L b v = zeroMask := by classical simp [pieceMask,hv]

theorem pieceMask_flag (b : I → Bool) (v : V) (j : Fin 3) :
    flagAt (pieceMask N L b v) j = true ↔ ∃ x y : Copy L,
      x.orig = v ∧ y.orig = N.nbr v j ∧ x.bits = b ∧ y.bits = b := by
  classical
  by_cases hx : ∃ x : Copy L, x.orig = v ∧ x.bits = b
  · obtain ⟨x,rfl,hx⟩ := hx
    rw [pieceMask_present N b x hx]
    have hloc : flagAt (buildMask (decide (colAt N x 0)) (decide (colAt N x 1))
        (decide (colAt N x 2))) j = decide (colAt N x j) := by
      fin_cases j <;> simp [flagAt,buildFlags]
    rw [hloc,decide_eq_true_eq,colAt,goodAt_iff]
    constructor
    · rintro ⟨y,hy,hyb⟩; exact ⟨x,y,rfl,hy,hx,hyb.trans hx⟩
    · rintro ⟨z,y,hz,hy,hzb,hyb⟩; exact ⟨y,hy,hyb.trans hx.symm⟩
  · rw [pieceMask_absent N b v hx]
    have zz : flagAt zeroMask j = false := by fin_cases j <;> decide
    rw [zz]
    constructor
    · intro h; contradiction
    · rintro ⟨x, y, h, _, he, _⟩
      exact (hx ⟨x,h,he⟩).elim

theorem pieceMask_one_point (irrefl : Irreflexive adj) (sym : Symmetric adj)
    {x : Copy L} {b : I → Bool} (hx : x.bits = b) :
    ∀ m : Mask, subMask m (pieceMask N L b x.orig) →
      m = zeroMask ∨ m = pieceMask N L b x.orig := by
  classical
  rw [pieceMask_present N b x hx]
  apply buildMinimal_local
  by_cases hs : ∃ i, Endpoint M i x.orig
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨p,a,b,hpa,hpb,hab,hcol,hp,ha,hb⟩ := colAt_endpoint N irrefl sym x i hi
    have eq (j : Fin 3) : decide (colAt N x j) = decide (j = p ∨ j = a) := by simp [hcol]
    simp only [eq]
    fin_cases p <;> fin_cases a <;> simp_all
  · push_neg at hs
    have h := colAt_unselected N x hs
    simp [h]

#print axioms colAt_endpoint
#print axioms pieceMask_flag
#print axioms pieceMask_one_point
end TIR2.V88.Separators
