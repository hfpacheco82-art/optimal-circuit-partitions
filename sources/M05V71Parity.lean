import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace M05.V71

abbrev Bit := ZMod 2

theorem bit_add_self (x : Bit) : x + x = 0 := by
  rw [← two_mul]
  have h : (2 : Bit) = 0 := by decide
  rw [h, zero_mul]

theorem bit_add_cancel (x y : Bit) : x + (x + y) = y := by
  rw [← add_assoc, bit_add_self, zero_add]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

abbrev Half (E : Type*) := E × Bool

variable (vert : Half E → V)

def ports (v : V) : Finset (Half E) := Finset.univ.filter fun p => vert p = v

def sumPorts (a : Half E → Bit) (v : V) : Bit := ∑ p ∈ ports vert v, a p

def obsL (a : Half E → Bit) : V → Bit := sumPorts vert a

def halfBits (h : V → Bit) (a : Half E → Bit) : Half E → Bit :=
  fun p => h (vert p) + a p

def obsE (b : Half E → Bit) : E → Bit :=
  fun e => b (e,false) + b (e,true)

def recoverStar (l : V → Bit) (b : Half E → Bit) : V → Bit :=
  fun v => l v + sumPorts vert b v

def recoverCorner (l : V → Bit) (b : Half E → Bit) : Half E → Bit :=
  fun p => recoverStar vert l b (vert p) + b p

theorem sumPorts_congr (v : V) (a b : Half E → Bit)
    (h : ∀ p : Half E, vert p = v → a p = b p) :
    sumPorts vert a v = sumPorts vert b v := by
  apply Finset.sum_congr rfl
  intro p hp
  exact h p (Finset.mem_filter.mp hp).2

theorem sum_halfBits (cubic : ∀ v, (ports vert v).card = 3)
    (h : V → Bit) (a : Half E → Bit) (v : V) :
    sumPorts vert (halfBits vert h a) v = h v + sumPorts vert a v := by
  rw [sumPorts_congr vert v _ (fun p => h v + a p) (by intro p hp; simp [halfBits,hp])]
  unfold sumPorts
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, cubic]
  have h3 : (3 : Bit) = 1 := by decide
  rw [Nat.cast_ofNat,h3,one_mul]

theorem star_roundtrip (cubic : ∀ v, (ports vert v).card = 3)
    (h : V → Bit) (a : Half E → Bit) :
    recoverStar vert (obsL vert a) (halfBits vert h a) = h := by
  funext v
  unfold recoverStar obsL
  rw [sum_halfBits vert cubic]
  rw [add_left_comm, bit_add_self, add_zero]

theorem corner_roundtrip (cubic : ∀ v, (ports vert v).card = 3)
    (h : V → Bit) (a : Half E → Bit) :
    recoverCorner vert (obsL vert a) (halfBits vert h a) = a := by
  funext p
  unfold recoverCorner
  rw [star_roundtrip vert cubic]
  exact bit_add_cancel (h (vert p)) (a p)

theorem halfBits_roundtrip (l : V → Bit) (b : Half E → Bit) :
    halfBits vert (recoverStar vert l b) (recoverCorner vert l b) = b := by
  funext p
  exact bit_add_cancel (recoverStar vert l b (vert p)) (b p)

theorem obsL_roundtrip (cubic : ∀ v, (ports vert v).card = 3)
    (l : V → Bit) (b : Half E → Bit) :
    obsL vert (recoverCorner vert l b) = l := by
  funext v
  change sumPorts vert (halfBits vert (recoverStar vert l b) b) v = l v
  rw [sum_halfBits vert cubic]
  unfold recoverStar
  rw [add_assoc, bit_add_self, add_zero]

def localEquiv (cubic : ∀ v, (ports vert v).card = 3) :
    ((V → Bit) × (Half E → Bit)) ≃ ((V → Bit) × (Half E → Bit)) where
  toFun x := (obsL vert x.2, halfBits vert x.1 x.2)
  invFun x := (recoverStar vert x.1 x.2, recoverCorner vert x.1 x.2)
  left_inv x := Prod.ext (star_roundtrip vert cubic x.1 x.2) (corner_roundtrip vert cubic x.1 x.2)
  right_inv x := Prod.ext (obsL_roundtrip vert cubic x.1 x.2) (halfBits_roundtrip vert x.1 x.2)

def edgeChoose (A z : E → Bit) : Half E → Bit :=
  fun p => if p.2 then A p.1 + z p.1 else z p.1

theorem obsE_choose (A z : E → Bit) : obsE (edgeChoose A z) = A := by
  funext e
  change z e + (A e + z e) = A e
  rw [add_comm (A e), bit_add_cancel]

theorem edgeChoose_recover (b : Half E → Bit) :
    edgeChoose (obsE b) (fun e => b (e,false)) = b := by
  funext p
  rcases p with ⟨e, h⟩
  cases h
  · rfl
  · change (b (e,false) + b (e,true)) + b (e,false) = b (e,true)
    rw [add_comm, bit_add_cancel]

def edgeEquiv : (Half E → Bit) ≃ ((E → Bit) × (E → Bit)) where
  toFun b := (obsE b, fun e => b (e,false))
  invFun p := edgeChoose p.1 p.2
  left_inv := edgeChoose_recover
  right_inv p := Prod.ext (obsE_choose p.1 p.2) rfl

def zeroEnd (A : E → Bit) : Half E → Bit := edgeChoose A (fun _ => 0)

theorem odd_row_realized (cubic : ∀ v, (ports vert v).card = 3)
    (L : V → Bit) (A : E → Bit) :
    ∃ (h : V → Bit) (a : Half E → Bit),
      obsL vert a = L ∧ obsE (halfBits vert h a) = A ∧
      (∀ e, halfBits vert h a (e,false) = 0) := by
  refine ⟨recoverStar vert L (zeroEnd A), recoverCorner vert L (zeroEnd A),
    obsL_roundtrip vert cubic L _, ?_, ?_⟩
  · rw [halfBits_roundtrip]
    exact obsE_choose A _
  · rw [halfBits_roundtrip]
    intro e
    rfl

def rawTotal (h : V → Bit) (a : Half E → Bit) : Bit :=
  (∑ v, h v) + ∑ p, a p

theorem sum_ports_all (a : Half E → Bit) : (∑ v, sumPorts vert a v) = ∑ p, a p := by
  classical
  simp only [sumPorts,ports,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [eq_comm]

theorem half_as_edges (b : Half E → Bit) :
    (∑ p, b p) = ∑ e, obsE b e := by
  rw [Fintype.sum_prod_type]
  simp [obsE, add_comm]

theorem raw_parity_compressed (cubic : ∀ v, (ports vert v).card = 3)
    (h : V → Bit) (a : Half E → Bit) :
    rawTotal h a = ∑ e, obsE (halfBits vert h a) e := by
  unfold rawTotal
  rw [← half_as_edges, ← sum_ports_all vert a, ← sum_ports_all vert (halfBits vert h a)]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => (sum_halfBits vert cubic h a v).symm)

end M05.V71
