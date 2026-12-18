import M05V70Geometry
import M05V70LP
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

def selected (m : Mask) (i : Fin 4) : Bool :=
  if i = 0 then m.1 else if i = 1 then m.2.1 else if i = 2 then m.2.2.1 else m.2.2.2

def row (j : Fin 3) : Finset (Fin 4) :=
  Finset.univ.filter fun i => i.val ≠ j.val

theorem row_size (j : Fin 3) : (row j).card = 3 := by
  fin_cases j <;> decide

theorem row_flag (m : Mask) (j : Fin 3) :
    Odd ((row j).filter (fun i => selected m i)).card ↔ flagAt m j = true := by
  obtain ⟨a,b,c,u⟩ := m
  fin_cases j <;> cases a <;> cases b <;> cases c <;> cases u <;>
    norm_num [row,selected,flagAt,flags,Nat.odd_iff] <;> decide

theorem row_count (m : Mask) :
    t m = ∑ j : Fin 3, (flagAt m j).toNat := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ,Fin.sum_univ_succ]
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;> decide

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
variable (m : C → V → Mask) (z : C → ℚ)

def pointColumn (c : C) : Finset (V × Fin 4) :=
  Finset.univ.filter (fun i => selected (m c i.1) i.2)

def starCornerRow (v : V) (j : Fin 3) : Finset (V × Fin 4) :=
  (row j).map ⟨fun i => (v,i), by intro a b h; exact (Prod.mk.inj h).2⟩

theorem starCornerRow_odd (v : V) (j : Fin 3) : Odd (starCornerRow v j).card := by
  rw [starCornerRow,Finset.card_map,row_size]
  decide

theorem column_row_intersect (c : C) (v : V) (j : Fin 3) :
    (starCornerRow v j ∩ pointColumn m c).card =
      ((row j).filter (fun i => selected (m c v) i)).card := by
  classical
  unfold starCornerRow pointColumn
  rw [← Finset.filter_mem_eq_inter]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [Finset.filter_map]
  simp [Function.comp_def]

theorem parity_mass_is_flag_mass (v : V) (j : Fin 3) :
    (∑ c, z c * (if Odd (starCornerRow v j ∩ pointColumn m c).card then 1 else 0)) =
    ∑ c, z c * ((flagAt (m c v) j).toNat:ℚ) := by
  apply Finset.sum_congr rfl
  intro c hc
  simp only [column_row_intersect m c v j,row_flag]
  cases h : flagAt (m c v) j <;> simp [h]

theorem actual_odd_rows_imply_aggregate
    (ho : ∀ H : Finset (V × Fin 4), Odd H.card →
      1 ≤ ∑ c, z c * (if Odd (H ∩ pointColumn m c).card then 1 else 0))
    (v : V) : 3 ≤ parityMass m z v := by
  have H (j : Fin 3) := ho (starCornerRow v j) (starCornerRow_odd v j)
  simp_rw [parity_mass_is_flag_mass m z v] at H
  have HS := Finset.sum_le_sum (s := Finset.univ) (fun j _ => H j)
  unfold parityMass
  simp_rw [row_count]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  norm_num at HS
  exact HS

end TIR2.Amigo05.V70
