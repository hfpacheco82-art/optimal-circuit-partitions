import V57Ports
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset

open scoped BigOperators
namespace TIR2.V57.Geometry

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]

structure Network (V E : Type*) [DecidableEq V] [Fintype E] where
  ends : E → Finset V
  loopless : ∀ e, (ends e).card = 2
  simple : Function.Injective ends
  cubic : ∀ v, (Finset.univ.filter (fun e => v ∈ ends e)).card = 3

variable (G : Network V E)

def cut (S : Finset V) : Finset E := Finset.univ.filter (fun e => (S ∩ G.ends e).card = 1)
def inside (S : Finset V) : Finset E := Finset.univ.filter (fun e => (S ∩ G.ends e).card = 2)
def ports (v : V) : Finset E := Finset.univ.filter (fun e => v ∈ G.ends e)

def Incident (a b : V) : Prop := ∃ e, a ∈ G.ends e ∧ b ∈ G.ends e

def HasDiamond : Prop :=
  ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
    Incident G a b ∧ Incident G a c ∧ Incident G a d ∧ Incident G b c ∧ Incident G b d

theorem mem_ports (v : V) (e : E) : e ∈ ports G v ↔ v ∈ G.ends e := by
  simp [ports]

theorem cubicPorts_simple {a b : V} (hne : a ≠ b) : (ports G a ∩ ports G b).card ≤ 1 := by
  have two_eq (e : E) (ha : a ∈ G.ends e) (hb : b ∈ G.ends e) :
      ({a,b} : Finset V) = G.ends e :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
      (by rw [G.loopless]; simp [hne])
  apply Finset.card_le_one.mpr
  intro e he f hf
  rcases Finset.mem_inter.mp he with ⟨hea,heb⟩
  rcases Finset.mem_inter.mp hf with ⟨hfa,hfb⟩
  exact G.simple ((two_eq e ((mem_ports G a e).mp hea) ((mem_ports G b e).mp heb)).symm.trans
    (two_eq f ((mem_ports G a f).mp hfa) ((mem_ports G b f).mp hfb)))

def toCubicPorts : CubicPorts V E :=
  ⟨ports G,G.cubic,fun {_ _} h => cubicPorts_simple G h⟩

theorem local_double_count (S : Finset V) : 3*S.card = (cut G S).card + 2*(inside G S).card := by
  have count (e : E) : (∑ w ∈ S, if w ∈ G.ends e then 1 else 0) = (S ∩ G.ends e).card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    simp
  have cnt : 3*S.card = ∑ e, (S ∩ G.ends e).card := calc
    3*S.card = ∑ v ∈ S, (ports G v).card := by
      change 3*S.card = ∑ v ∈ S, (Finset.univ.filter (fun e => v ∈ G.ends e)).card
      simp [G.cubic, Nat.mul_comm]
    _ = ∑ v ∈ S, ∑ e, if v ∈ G.ends e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp [ports]
    _ = ∑ e, ∑ v ∈ S, if v ∈ G.ends e then 1 else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun e _ => count e
  have count' (e : E) : (S ∩ G.ends e).card = (if e ∈ cut G S then 1 else 0) +
      (if e ∈ inside G S then 2 else 0) := by
    have H := Finset.card_le_card (Finset.inter_subset_right : S ∩ G.ends e ⊆ G.ends e)
    rw [G.loopless] at H
    simp only [cut,inside,Finset.mem_filter,Finset.mem_univ,true_and]
    split_ifs <;> omega
  rw [cnt]
  simp_rw [count',Finset.sum_add_distrib,← Finset.sum_filter]
  simp [Nat.mul_comm]

/-- Every edge has two endpoints; summing the star incidences over a set of
vertices records exactly the parity of that edge in the edge boundary. -/
theorem sum_stars_coordinate (S : Finset V) (e : E) :
    (∑ v ∈ S, if v ∈ G.ends e then (1:ZMod 2) else 0) =
      if e ∈ cut G S then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have H := Finset.card_le_card (Finset.inter_subset_right : S ∩ G.ends e ⊆ G.ends e)
  rw [G.loopless] at H
  simp only [cut,Finset.mem_filter,Finset.mem_univ,true_and]
  have cases' : (S∩G.ends e).card = 0 ∨ (S∩G.ends e).card = 1 ∨ (S∩G.ends e).card = 2 := by omega
  rcases cases' with h|h|h <;> simp [h] <;> decide

theorem pure_stars_global [Fintype V]
    (connected : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (cut G S).Nonempty)
    {S : Finset V} (hne : S.Nonempty)
    (hx : ∀ e, (∑ v ∈ S, if v ∈ G.ends e then (1:ZMod 2) else 0) = 0) :
    S = Finset.univ := by
  by_contra hn
  obtain ⟨e,he⟩ := connected S hne hn
  have h := hx e
  rw [sum_stars_coordinate G S, if_pos he] at h
  exact one_ne_zero h

theorem pure_stars_no_prescribed_proper_size [Fintype V]
    (connected : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (cut G S).Nonempty)
    {S : Finset V} {k : ℕ} (hsize : S.card = k) (hk : 0 < k) (hV : k < Fintype.card V)
    (hx : ∀ e, (∑ v ∈ S, if v ∈ G.ends e then (1:ZMod 2) else 0) = 0) :
    False := by
  have hn : S.Nonempty := Finset.card_pos.mp (hsize ▸ hk)
  rw [pure_stars_global G connected hn hx,Finset.card_univ] at hsize
  omega

theorem four_star_boundary_count (S : Finset V) (hS : S.card = 4) (hcut : (cut G S).card = 2) :
    (inside G S).card = 5 := by
  have H := local_double_count G S
  omega

end TIR2.V57.Geometry

#print axioms TIR2.V57.Geometry.cubicPorts_simple
#print axioms TIR2.V57.Geometry.local_double_count
#print axioms TIR2.V57.Geometry.pure_stars_global
#print axioms TIR2.V57.Geometry.pure_stars_no_prescribed_proper_size
#print axioms TIR2.V57.Geometry.four_star_boundary_count
