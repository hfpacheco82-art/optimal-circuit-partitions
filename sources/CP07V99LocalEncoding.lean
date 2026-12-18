import CP07V99Dimension
import CP07V99Finite

open TIR2.V57.Geometry TIR2.Amigo05.V70

namespace TIR2.CP07.V99

/-- On the three corner slots both the order of the flags and the order of
the omitted corners must be permuted. The fourth slot is fixed. -/
def extendPort (σ : Fin 3 ≃ Fin 3) (i : Fin 4) : Fin 4 :=
  if h : i.val < 3 then (σ ⟨i.val,h⟩).castSucc else 3

theorem extendPort_injective (σ : Fin 3 ≃ Fin 3) :
    Function.Injective (extendPort σ) := by
  intro i j h
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · simp only [extendPort, dif_pos hi, dif_pos hj] at h
    exact Fin.ext (congrArg (fun x : Fin 3 => x.val) (σ.injective (Fin.castSucc_injective _ h)))
  · have H := congrArg Fin.val h
    simp [extendPort, hi, hj] at H
    exact (Nat.ne_of_lt (σ ⟨i.val,hi⟩).isLt H).elim
  · have H := congrArg Fin.val h
    simp [extendPort, hi, hj] at H
    exact (Nat.ne_of_lt (σ ⟨j.val,hj⟩).isLt H.symm).elim
  · exact Fin.ext (by omega)

theorem local_encoding_table (b0 b1 b2 : Bool) (m : Mask)
    (h0 : flagAt m 0 = b0) (h1 : flagAt m 1 = b1) (h2 : flagAt m 2 = b2) :
    ∀ i : Fin 4,
      ((localLift b0 b1 b2) ^^^ (if selected m 2 then 7 else 0)).testBit i = selected m i := by
  have H : ∀ a b c s : Bool, ∀ i : Fin 4,
       ((localLift (flagAt (a,b,c,s) 0) (flagAt (a,b,c,s) 1) (flagAt (a,b,c,s) 2))
         ^^^ (if selected (a,b,c,s) 2 then 7 else 0)).testBit i = selected (a,b,c,s) i := by decide
  obtain ⟨a,b,c,s⟩ := m
  rw [← h0, ← h1, ← h2]
  exact H a b c s

theorem flag_table (m : Mask) (i : Fin 3) :
    flagAt m i = xor (xor (xor (selected m 0) (selected m 1))
      (xor (selected m 2) (selected m 3))) (selected m i.castSucc) := by
  have H : ∀ a b c s : Bool, ∀ i : Fin 3,
    flagAt (a,b,c,s) i = xor (xor (xor (selected (a,b,c,s) 0) (selected (a,b,c,s) 1))
      (xor (selected (a,b,c,s) 2) (selected (a,b,c,s) 3))) (selected (a,b,c,s) i.castSucc) := by decide
  obtain ⟨a,b,c,s⟩ := m
  exact H a b c s i

theorem total_relabel (σ : Fin 3 ≃ Fin 3) (f : Fin 3 → Bool) :
    xor (f (σ 0)) (xor (f (σ 1)) (f (σ 2))) = xor (f 0) (xor (f 1) (f 2)) := by
  have h01 : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (σ.injective h)
  have h02 : σ 0 ≠ σ 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (σ.injective h)
  have h12 : σ 1 ≠ σ 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (σ.injective h)
  generalize e0 : σ 0 = a at *
  generalize e1 : σ 1 = b at *
  generalize e2 : σ 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;>
    cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl

theorem flag_star (m : Mask) :
    selected m 3 = xor (flagAt m 0) (xor (flagAt m 1) (flagAt m 2)) := by
  have H : ∀ a b c s : Bool, selected (a,b,c,s) 3 =
    xor (flagAt (a,b,c,s) 0) (xor (flagAt (a,b,c,s) 1) (flagAt (a,b,c,s) 2)) := by decide
  obtain ⟨a,b,c,s⟩ := m
  exact H a b c s

theorem selected_corner (m : Mask) (i : Fin 3) :
    selected m i.castSucc =
      xor (flagAt m i) (xor (flagAt m 2) (selected m 2)) := by
  -- In this expression the selected bit must not be used as an invariant;
  -- eliminate it via the total parity instead.
  have h := flag_table m i
  have hj := flag_table m 2
  have hc : ∀ a b c p q : Bool, b = xor p a → c = xor p q →
      a = xor b (xor c q) := by decide
  exact hc _ _ _ _ _ h hj


/-- Reordering incident edges requires reordering the three non-star bits.
The free kernel bit must be read from the corner assigned to slot 2. -/
theorem local_encoding_relabel (σ : Fin 3 ≃ Fin 3) (m : Mask) (i : Fin 4) :
    ((localLift (flagAt m (σ 0)) (flagAt m (σ 1)) (flagAt m (σ 2))) ^^^
      (if selected m (σ 2).castSucc then 7 else 0)).testBit i =
        selected m (extendPort σ i) := by
  let f : Fin 3 → Bool := fun j => flagAt m (σ j)
  let n := localCoordinates.symm (f,selected m (σ 2).castSucc)
  have hn := localCoordinates_flags f (selected m (σ 2).castSucc)
  have ht : selected n 2 = selected m (σ 2).castSucc := by
    simpa [selected,n] using localCoordinates_corner f (selected m (σ 2).castSucc)
  have tab := local_encoding_table (f 0) (f 1) (f 2) n
    (congrFun hn 0) (congrFun hn 1) (congrFun hn 2) i
  rw [ht] at tab
  refine tab.trans ?_
  by_cases h : i.val < 3
  · let j : Fin 3 := ⟨i.val,h⟩
    change selected n j.castSucc = selected m (extendPort σ i)
    simp only [extendPort,dif_pos h]
    rw [selected_corner n j,congrFun hn j,congrFun hn 2,ht]
    have H := flag_table m (σ j)
    have H2 := flag_table m (σ 2)
    have F : ∀ a b c p q : Bool, b = xor p a → c = xor p q →
        xor b (xor c q) = a := by decide
    exact F _ _ _ _ _ H H2
  · have hi : i = 3 := Fin.ext (by omega)
    rw [hi, flag_star n]
    simp only [extendPort,dif_neg (show ¬(3 : Fin 4).val < 3 by decide)]
    rw [congrFun hn 0,congrFun hn 1,congrFun hn 2,flag_star m]
    exact total_relabel σ (flagAt m)

#print axioms local_encoding_relabel
end TIR2.CP07.V99
