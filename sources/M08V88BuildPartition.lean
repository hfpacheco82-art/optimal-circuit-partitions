import M08V88BuildMinimal
import M08V88GraphCount

namespace TIR2.V88.Separators

open TIR2.V57.Geometry TIR2.Amigo05.V70
variable {V I : Type*}
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} (L : SideLabels M)
variable (N : Numbering (adj := adj))

local notation "Reach" => Relation.ReflTransGen

def hasPoint (m : Mask) (j : Fin 4) : Bool :=
  if j = 0 then m.1 else if j = 1 then m.2.1 else if j = 2 then m.2.2.1 else m.2.2.2

def trio : Mask := (true,true,true,false)

def corner (j : Fin 3) : Mask := (j == 0,j == 1,j == 2,false)

def dlocal (j : Fin 3) : Mask := (j == 0,j == 1,j == 2,true)

@[simp] theorem hasPoint_zero (j : Fin 4) : hasPoint zeroMask j = false := by fin_cases j <;> decide
@[simp] theorem hasPoint_star (j : Fin 4) : hasPoint starMask j = true ↔ j.val = 3 := by fin_cases j <;> decide
@[simp] theorem hasPoint_trio (j : Fin 4) : hasPoint trio j = true ↔ j.val ≠ 3 := by fin_cases j <;> decide
@[simp] theorem hasPoint_corner (k : Fin 3) (j : Fin 4) :
    hasPoint (corner k) j = true ↔ j.val = k.val := by fin_cases k <;> fin_cases j <;> decide
@[simp] theorem hasPoint_dlocal (k : Fin 3) (j : Fin 4) :
    hasPoint (dlocal k) j = true ↔ j.val = k.val ∨ j.val = 3 := by fin_cases k <;> fin_cases j <;> decide
@[simp] theorem flag_dlocal (p j : Fin 3) : flagAt (dlocal p) j = true ↔ j = p := by
  fin_cases p <;> fin_cases j <;> decide
@[simp] theorem flag_trio (j : Fin 3) : flagAt trio j = false := by fin_cases j <;> decide

theorem mask_eq_of_hasPoint (a b : Mask) (h : ∀ j, hasPoint a j = hasPoint b j) :
    a = b := by
  have H0 := h 0
  have H1 := h 1
  have H2 := h 2
  have H3 := h 3
  rcases a with ⟨a₀,a₁,a₂,a₃⟩
  rcases b with ⟨p,q,r,s⟩
  simp [hasPoint] at H0 H1 H2 H3
  simp_all

theorem point_of_nonzero (m : Mask) (hm : m ≠ zeroMask) : ∃ j, hasPoint m j = true := by
  by_contra! h
  apply hm
  apply mask_eq_of_hasPoint
  intro j
  simp [Bool.eq_false_iff,h]

theorem opposite_idx_exists (sym : Symmetric adj) (i : I) (v : V) (h : Endpoint M i v) :
    ∃ j, Endpoint M i (N.nbr v j) := by
  rcases h with rfl|rfl
  · obtain ⟨j,hj⟩ := (N.adjNbr _ _).mp (M.edge i).1
    exact ⟨j,.inr hj⟩
  · obtain ⟨j,hj⟩ := (N.adjNbr _ _).mp (sym (M.edge i).1)
    exact ⟨j,.inl hj⟩

noncomputable def spliceIdx (sym : Symmetric adj) (i : I) (v : V) (h : Endpoint M i v) : Fin 3 :=
  Classical.choose (opposite_idx_exists N sym i v h)

theorem spliceIdx_spec (sym : Symmetric adj) (i : I) (v : V) (h : Endpoint M i v) :
    Endpoint M i (N.nbr v (spliceIdx N sym i v h)) :=
  Classical.choose_spec (opposite_idx_exists N sym i v h)

theorem endpoint_nbr_ne_self (irrefl : Irreflexive adj) (v : V) (j : Fin 3) :
    N.nbr v j ≠ v := fun h => irrefl v (by simpa only [h] using adjPort N v j)

theorem spliceIdx_unique (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (i : I) (v : V) (h : Endpoint M i v) (j : Fin 3) :
    Endpoint M i (N.nbr v j) ↔ j = spliceIdx N sym i v h := by
  constructor
  · intro hn
    have H := spliceIdx_spec N sym i v h
    have hj := endpoint_nbr_ne_self N irrefl v j
    have hk := endpoint_nbr_ne_self N irrefl v (spliceIdx N sym i v h)
    apply N.inject v
    rcases h with h|h <;> rcases hn with hn|hn <;> rcases H with H|H <;> grind
  · rintro rfl
    exact spliceIdx_spec N sym i v h

noncomputable def DMask (sym : Symmetric adj) (i : I) (v : V) : Mask := by
  classical
  exact if h : Endpoint M i v then dlocal (spliceIdx N sym i v h) else zeroMask

noncomputable def TMask [DecidableEq V] (u v : V) : Mask :=
  if v = u then trio else zeroMask

@[simp] theorem DMask_here (sym : Symmetric adj) (i : I) (v : V) (h : Endpoint M i v) :
    DMask (M := M) N sym i v = dlocal (spliceIdx N sym i v h) := by classical simp [DMask,h]

@[simp] theorem DMask_off (sym : Symmetric adj) (i : I) (v : V) (h : ¬ Endpoint M i v) :
    DMask (M := M) N sym i v = zeroMask := by classical simp [DMask,h]

theorem DMask_flag (sym : Symmetric adj) (irrefl : Irreflexive adj) (i : I) (v : V)
    (j : Fin 3) : flagAt (DMask (M := M) N sym i v) j = true ↔
      Endpoint M i v ∧ Endpoint M i (N.nbr v j) := by
  classical
  by_cases h : Endpoint M i v
  · rw [DMask_here N sym i v h, flag_dlocal]
    exact ((spliceIdx_unique N sym irrefl i v h j).symm).trans (and_iff_right h).symm
  · simp [DMask_off N sym i v h,h]

theorem DMask_coherent (sym : Symmetric adj) (irrefl : Irreflexive adj) (i : I)
    (A : V → V → Prop) : OpenCoh N A (DMask (M := M) N sym i) := by
  intro v w j k h₁ h₂ _
  apply Bool.eq_iff_iff.mpr
  rw [DMask_flag N sym irrefl,DMask_flag N sym irrefl,h₁,h₂,and_comm]

instance instDecidableSubMask (m n : Mask) : Decidable (subMask m n) := by
  unfold subMask
  infer_instance

theorem local_d_one :
    ∀ (p j : Fin 3) (m : Mask), j ≠ p → subMask m (dlocal p) →
      flagAt m j = false → m = zeroMask ∨ m = dlocal p := by decide

theorem DMask_minimal (sym : Symmetric adj) (irrefl : Irreflexive adj) (i : I)
    {A : V → V → Prop}
    (hconn : ∀ v, Endpoint M i v →
      ∃ j : Fin 3, ¬ Endpoint M i (N.nbr v j) ∧ A v (N.nbr v j))
    (hA : A (M.left i) (M.right i)) :
    MinimalOpen N A (DMask (M := M) N sym i) := by
  classical
  let D := DMask (M := M) N sym i
  have off (z : V → Mask) (hz : ∀ v, subMask (z v) (D v)) (v : V)
      (h : ¬ Endpoint M i v) : z v = zeroMask := by
    apply sub_zero_eq
    simpa [D, DMask_off N sym i v h] using hz v
  have hdne (v : V) (h : Endpoint M i v) : D v ≠ zeroMask := by
    intro he
    have hh := (DMask_flag N sym irrefl i v (spliceIdx N sym i v h)).mpr
      ⟨h,spliceIdx_spec N sym i v h⟩
    change flagAt (D v) _ = true at hh
    simp [he] at hh
  refine ⟨DMask_coherent N sym irrefl i A, ⟨M.left i,hdne _ (.inl rfl)⟩,?_⟩
  intro z hz hcoh hzne
  have local_step (v : V) (h : Endpoint M i v) : z v = zeroMask ∨ z v = D v := by
    obtain ⟨j,hj,hje⟩ := hconn v h
    obtain ⟨k,hk⟩ := (N.adjNbr (N.nbr v j) v).mp (sym (adjPort N v j))
    have hjp : j ≠ spliceIdx N sym i v h :=
      fun hh => hj ((spliceIdx_unique N sym irrefl i v h j).mpr hh)
    have he := hcoh v (N.nbr v j) j k rfl hk hje
    rw [off z hz _ hj,zero_no_flag] at he
    have hz' := hz v
    change subMask (z v) (DMask (M := M) N sym i v) at hz'
    change z v = zeroMask ∨ z v = DMask (M := M) N sym i v
    rw [DMask_here N sym i v h] at hz' ⊢
    exact local_d_one _ _ _ hjp hz' he
  let l := M.left i
  let r := M.right i
  obtain ⟨p,hp⟩ := (N.adjNbr l r).mp (M.edge i).1
  obtain ⟨q,hq⟩ := (N.adjNbr r l).mp (sym (M.edge i).1)
  have f₁ : flagAt (D l) p = true := (DMask_flag N sym irrefl i l p).mpr
    ⟨.inl rfl,.inr hp⟩
  have f₂ : flagAt (D r) q = true := (DMask_flag N sym irrefl i r q).mpr
    ⟨.inr rfl,.inl hq⟩
  have hC := hcoh l r p q hp hq hA
  have both : z l = D l ∧ z r = D r := by
    rcases local_step l (.inl rfl) with hℓ|hℓ <;>
      rcases local_step r (.inr rfl) with hr|hr
    · obtain ⟨v,hv⟩ := hzne
      by_cases h : Endpoint M i v
      · rcases h with hh|hh
        · exact (hv (hh.symm ▸ hℓ)).elim
        · exact (hv (hh.symm ▸ hr)).elim
      · exact (hv (off z hz v h)).elim
    · rw [hℓ,hr,f₂,zero_no_flag] at hC; contradiction
    · rw [hℓ,hr,f₁,zero_no_flag] at hC; contradiction
    · exact ⟨hℓ,hr⟩
  funext v
  by_cases h : Endpoint M i v
  · rcases h with rfl|rfl
    · exact both.1
    · exact both.2
  · exact (off z hz v h).trans (DMask_off N sym i v h).symm

theorem local_trio_two :
    ∀ (m : Mask) (j k : Fin 3), j ≠ k → subMask m trio →
      flagAt m j = false → flagAt m k = false → m = zeroMask ∨ m = trio := by
  intro m j k hne hs hj hk
  rcases m with ⟨a,b,c,d⟩
  fin_cases j <;> fin_cases k <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [flagAt,flags,subMask,trio,zeroMask]

/-- A trio is still minimal with an open port: any pair of remaining
zero flags forces all the corner bits to agree. -/
theorem TMask_minimal_two [DecidableEq V] (sym : Symmetric adj)
    (A : V → V → Prop) (u : V)
    (hno : ∀ j, N.nbr u j ≠ u) (hA : ∃ j k : Fin 3, j ≠ k ∧ A u (N.nbr u j) ∧ A u (N.nbr u k)) :
    MinimalOpen N A (TMask u) := by
  refine ⟨?_,⟨u,by simp [TMask,trio,zeroMask]⟩,?_⟩
  · intro v w j k hv hw _
    by_cases v = u <;> by_cases w = u <;> simp [TMask, *]
  · intro m hm hc hne
    have hzero (v : V) (h : v ≠ u) : m v = zeroMask :=
      sub_zero_eq _ (by simpa [TMask,h] using hm v)
    have hmf (j : Fin 3) (he : A u (N.nbr u j)) : flagAt (m u) j = false := by
      obtain ⟨k,hk⟩ := (N.adjNbr (N.nbr u j) u).mp (sym (adjPort N u j))
      have hs := hc u (N.nbr u j) j k rfl hk he
      rw [hzero _ (hno j),zero_no_flag] at hs
      exact hs
    have hmu : m u ≠ zeroMask := by
      obtain ⟨v,hv⟩ := hne
      by_cases h : v = u
      · exact h ▸ hv
      · exact (hv (hzero v h)).elim
    obtain ⟨j,k,hjk,hj,hk⟩ := hA
    have f1 := hmf j hj
    have f2 := hmf k hk
    have f3 : subMask (m u) trio := by simpa [TMask] using hm u
    have hm' : m u = trio := (local_trio_two (m u) j k hjk f3 f1 f2).resolve_left hmu
    funext v
    by_cases h : v = u
    · subst v; simpa [TMask] using hm'
    · simpa [TMask,h] using hzero v h

#print axioms DMask_minimal
#print axioms TMask_minimal_two
end TIR2.V88.Separators
