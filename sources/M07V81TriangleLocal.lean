import M05V70Real

namespace TIR2.V81.Triangle
open TIR2.Amigo05.V70
noncomputable section

abbrev Flags := Bool × Bool × Bool
def A (r : ℝ) : ℝ := 5/12-r/2
def B (r : ℝ) : ℝ := 7/24+r/4
def P (r : ℝ) : ℝ := 1/4-r/2
def wc (r : ℝ) : ℝ := 1/6-r
def wt (r : ℝ) : ℝ := 1/24-r/4
def bit (b : Bool) : ℝ := if b then 1 else 0

def localPrice (r : ℝ) (m : Mask) : ℝ :=
  A r * bit m.1 + B r * bit m.2.1 + B r * bit m.2.2.1 + P r * bit m.2.2.2
  - wc r * bit (flags m).1 - wt r * bit (flags m).2.1 - wt r * bit (flags m).2.2

-- The first coordinate marks the external port at a vertex of the triangle.
def localMin (r : ℝ) : Flags → ℝ
  | (false,false,false) => 0
  | (true,true,true) => r
  | (false,true,true) => 1/3
  | (true,true,false) | (true,false,true) => 1/12+3*r/2
  | _ => 1/2

def localWinner : Flags → Mask
  | (false,false,false) => zeroMask
  | (true,true,true) => starMask
  | (false,true,true) => (true,false,false,false)
  | (true,false,true) => (false,true,false,false)
  | (true,true,false) => (false,false,true,false)
  | (true,false,false) => (true,false,false,true)
  | (false,true,false) => (false,true,false,true)
  | (false,false,true) => (false,false,true,true)

theorem localWinner_flags (f : Flags) : flags (localWinner f) = f := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> decide

theorem dual_normalization (r : ℝ) (hr : r ≤ 1/18) :
    A r + 2 * B r = 1 ∧ P r - wc r - 2 * wt r = r ∧ 0 < wc r ∧ 0 < wt r := by
  unfold A B P wc wt
  constructor
  · ring
  constructor
  · ring
  exact ⟨by linarith, by linarith⟩

theorem local_bound_and_tight (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1/18) (m : Mask) :
    localMin r (flags m) ≤ localPrice r m ∧
      (localPrice r m = localMin r (flags m) ↔ m = localWinner (flags m)) := by
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;>
    norm_num [localPrice,flags,localMin,localWinner,zeroMask,starMask,bit,A,B,P,wc,wt] <;>
    (first | constructor <;> linarith | linarith)

-- Edges are stored in the order (01,12,02).
def interface (r : ℝ) (e i : Flags) : ℝ :=
  localMin r (e.1,i.1,i.2.2) + localMin r (e.2.1,i.1,i.2.1)
    + localMin r (e.2.2,i.2.2,i.2.1)

def degree (e : Flags) : ℕ := e.1.toNat + e.2.1.toNat + e.2.2.toNat

def interfaceMin (r : ℝ) (e : Flags) : ℝ :=
  if degree e = 0 then 0 else if degree e = 1 then 1/2
    else if degree e = 2 then 1/6+3*r else 3*r

def interfaceWinner (e : Flags) : Flags :=
  (e.1 && e.2.1, e.2.1 && e.2.2, e.1 && e.2.2)

set_option maxHeartbeats 600000 in
theorem interface_bound_and_tight (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1/18) (e i : Flags) :
    interfaceMin r e ≤ interface r e i ∧
      (interface r e i = interfaceMin r e ↔ i = interfaceWinner e) := by
  obtain ⟨a,b,c⟩ := e
  obtain ⟨p,q,s⟩ := i
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases s <;>
    norm_num [interfaceMin,interface,interfaceWinner,degree,localMin] <;>
    (first | constructor <;> linarith | linarith)

def singleEdgeOrTriangle (i : Flags) : Prop := degree i = 1 ∨ degree i = 3

theorem interface_occupied_empty_exterior (r : ℝ) (i : Flags) (hi : i ≠ (false,false,false)) :
    1 ≤ interface r (false,false,false) i ∧
      (interface r (false,false,false) i = 1 ↔ singleEdgeOrTriangle i) := by
  obtain ⟨p,q,s⟩ := i
  cases p <;> cases q <;> cases s <;>
    norm_num [hi,interface,localMin,singleEdgeOrTriangle,degree] at *

#print axioms localWinner_flags
#print axioms dual_normalization
#print axioms local_bound_and_tight
#print axioms interface_bound_and_tight
#print axioms interface_occupied_empty_exterior

end
end TIR2.V81.Triangle
