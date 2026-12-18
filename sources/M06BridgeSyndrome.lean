import M06BridgeFull
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72

namespace M06.Bridge

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

def signature (p : V × Fin 4) (e : E) : ZMod 2 :=
  if p.1 ∈ G.ends e then
    if p.2 = 3 then 1 else if (L.port p.1) ⟨p.2.val % 3, Nat.mod_lt _ (by decide)⟩ = e then 0 else 1
  else 0

def toPointSet (m : V → Mask) : Finset (V × Fin 4) :=
  Finset.univ.filter fun p => selected (m p.1) p.2

def fromPointSet (S : Finset (V × Fin 4)) : V → Mask :=
  fun v => (decide ((v,0) ∈ S),decide ((v,1) ∈ S),decide ((v,2) ∈ S),decide ((v,3) ∈ S))

theorem mem_toPointSet (m : V → Mask) (v : V) (i : Fin 4) :
    (v,i) ∈ toPointSet m ↔ selected (m v) i = true := by simp [toPointSet]

theorem selected_fromPointSet (S : Finset (V × Fin 4)) (v : V) (i : Fin 4) :
    selected (fromPointSet S v) i = decide ((v,i) ∈ S) := by
  fin_cases i <;> rfl

def pointSetEquiv : (V → Mask) ≃ Finset (V × Fin 4) where
  toFun := toPointSet
  invFun := fromPointSet
  left_inv m := by
    funext v
    unfold fromPointSet
    simp [mem_toPointSet,selected]
  right_inv S := by
    ext ⟨v,i⟩
    simp [mem_toPointSet,selected_fromPointSet]

theorem pointSet_subset (m n : V → Mask) :
    toPointSet m ⊆ toPointSet n ↔ ∀ v, subMask (m v) (n v) := by
  constructor
  · intro h v
    have H (i : Fin 4) : selected (m v) i = true → selected (n v) i = true := by
      simpa only [mem_toPointSet] using @h (v,i)
    exact ⟨H 0,H 1,H 2,H 3⟩
  · rintro h ⟨v,i⟩
    rw [mem_toPointSet,mem_toPointSet]
    fin_cases i
    · exact (h v).1
    · exact (h v).2.1
    · exact (h v).2.2.1
    · exact (h v).2.2.2

theorem pointSet_nonempty (m : V → Mask) : (toPointSet m).Nonempty ↔ ∃ v, m v ≠ zeroMask := by
  constructor
  · rintro ⟨⟨v,i⟩,h⟩
    refine ⟨v,fun hz => ?_⟩
    rw [mem_toPointSet,hz] at h
    fin_cases i <;> contradiction
  · rintro ⟨v,hv⟩
    let a := m v
    have H : a ≠ zeroMask → ∃ i : Fin 4, selected a i = true := by
      obtain ⟨s,t,u,w⟩ := a
      cases s <;> cases t <;> cases u <;> cases w <;>
        (first | exact fun h => (h rfl).elim | exact fun _ => ⟨0,rfl⟩ | exact fun _ => ⟨1,rfl⟩ |
          exact fun _ => ⟨2,rfl⟩ | exact fun _ => ⟨3,rfl⟩)
    obtain ⟨i,hi⟩ := H hv
    exact ⟨(v,i),(mem_toPointSet m v i).2 hi⟩

theorem local_syndrome (m : V → Mask) (v : V) (e : E) :
    (∑ i : Fin 4, if selected (m v) i then signature L (v,i) e else 0) =
      if e ∈ localActive L m v then 1 else 0 := by
  have HT (i : Fin 3) : L.port v i ∈ localActive L m v ↔ flagAt (m v) i = true := by
    simp [localActive,(L.port v).injective.eq_iff]
  by_cases hv : v ∈ G.ends e
  · obtain ⟨j,hj⟩ := port_onto L v e ((mem_ports G v e).2 hv)
    subst e
    simp only [HT,Fin.sum_univ_four]
    have he (i : Fin 4) : signature L (v,i) (L.port v j) =
        if i = 3 ∨ i.val ≠ j.val then 1 else 0 := by
      fin_cases i <;> fin_cases j <;> simp [signature,hv,(L.port v).injective.eq_iff] <;> exact hv
    simp only [he]
    obtain ⟨a,b,c,u⟩ := m v
    fin_cases j <;> cases a <;> cases b <;> cases c <;> cases u <;> decide
  · have H : e ∉ localActive L m v := fun h => hv (local_active_end L m v h)
    simp [H,signature,hv]

theorem pointSet_zero_iff (m : V → Mask) :
    (∀ e, ∑ p ∈ toPointSet m, signature L p e = 0) ↔ coherent L m := by
  rw [coherent_iff_zero_syndrome]
  have H (e : E) : (∑ p ∈ toPointSet m, signature L p e) =
      (↑(∑ v, (if e∈localActive L m v then (1:ℕ) else 0) : ℕ) : ZMod 2) := by
    unfold toPointSet
    rw [Finset.sum_filter,Fintype.sum_prod_type,Nat.cast_sum]
    simp_rw [local_syndrome L]
    apply Finset.sum_congr rfl
    intro v _
    split <;> simp
  constructor
  · intro h e
    have hh := h e
    rw [H] at hh
    exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp hh)
  · intro h e
    rw [H]
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_iff_two_dvd.mp (h e))

def IsLiteralCircuit (S : Finset (V × Fin 4)) : Prop :=
  S.Nonempty ∧ (∀ e, ∑ p ∈ S, signature L p e = 0) ∧
  ∀ A ⊆ S, A.Nonempty → (∀ e, ∑ p ∈ A, signature L p e = 0) → A = S

theorem literalCircuit_iff_minimal (m : V → Mask) :
    IsLiteralCircuit L (toPointSet m) ↔ minimal L m := by
  rw [IsLiteralCircuit,pointSet_nonempty,pointSet_zero_iff L]
  constructor
  · rintro ⟨hn,hc,h⟩
    refine ⟨hc,hn,?_⟩
    intro n hsub hnz hnn
    exact pointSetEquiv.injective (h _ ((pointSet_subset _ _).2 hsub)
      ((pointSet_nonempty _).2 hnn) ((pointSet_zero_iff L _).2 hnz))
  · rintro ⟨hc,hn,h⟩
    refine ⟨hn,hc,?_⟩
    intro A hsub hNe hz
    obtain ⟨n,rfl⟩ := pointSetEquiv.surjective A
    rw [h _ ((pointSet_subset _ _).1 hsub) ((pointSet_zero_iff L _).1 hz) ((pointSet_nonempty _).1 hNe)]
    rfl

end M06.Bridge
