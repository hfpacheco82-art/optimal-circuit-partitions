import Lean
namespace TIR2V106Data
def masks : List Nat := [7, 9, 112, 144, 1188, 1792, 2314, 2624, 4368, 8705, 16588, 28672, 36866, 40992, 52224]
def rows : List Nat := [1, 2, 4, 8, 11, 13, 14, 16, 32, 64, 100, 128, 256, 1024, 4096]
def range16 := List.range 16
def range15 := List.range 15
def bit (a i : Nat) : Nat := (a / 2^i) % 2
def parity (a b : Nat) := ((range16.map fun i => bit a i * bit b i).sum) % 2
def A (i j : Nat) : Int := Int.ofNat (parity (rows[i]!) (masks[j]!))
def K : List (List Int) := [[16, 16, 16, -8, -8, -8, -8, 0, 0, 0, 0, 0, 0, 0, 0], [16, -8, -8, 16, -8, -8, 16, 0, 0, 0, 0, 0, 0, 0, 0], [16, 16, -8, -8, -8, -8, -8, 0, 24, 24, -24, 0, 0, 0, 0], [16, 16, -32, -8, -8, -8, -8, 0, 0, 0, 0, 48, 0, 0, 0], [-8, -8, 16, -8, -8, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0], [40, 16, -32, -32, -8, -32, -8, -48, 24, 24, -24, 48, 48, 0, 0], [-8, 16, -8, 16, -8, 16, -8, 0, 0, 0, 0, 0, 0, 0, 0], [-8, -8, -8, -8, -8, 16, 16, 0, -24, 24, 24, 0, 0, 0, 0], [-32, -32, 40, 16, 16, 16, 16, 48, -24, -24, 24, -48, 0, 0, 0], [16, -8, -8, -8, 16, 16, -8, 0, 0, 0, 0, 0, 0, 0, 0], [-8, -8, 16, 16, 16, -8, -8, 0, 0, 0, 0, 0, 0, 0, 0], [40, 16, -32, -8, -32, -8, -32, -48, 24, 24, -24, 48, 0, 0, 48], [-8, 16, -8, -8, 16, -8, 16, 0, 0, 0, 0, 0, 0, 0, 0], [-8, -8, -8, 16, 16, -8, -8, 0, 24, -24, 24, 0, 0, 0, 0], [-32, -8, 16, 40, 16, 16, -8, 48, -24, -24, 24, -48, -48, 48, 0]]
def dep : List Nat := [21844,23138,26258,255]
def flags (a : Nat) := (parity a 14,parity a 224)
def opened : List Nat := [6,4,2,6,24,16,8,24,40,34,10,42,48,36,20,52]
def xorSum (xs : List Nat) := xs.foldl Nat.xor 0
theorem exact_triple_coverage :
  range16.all (fun i => (masks.map fun c => bit c i).sum == 3) = true := by decide
theorem terminal_counts :
  (masks.filter fun c => flags c == (1,0)).length = 3 ∧
  (masks.filter fun c => flags c == (0,1)).length = 3 ∧
  (masks.filter fun c => flags c == (1,1)).length = 0 := by decide
theorem opened_relations :
  masks.all (fun c => xorSum ((range16.filter fun i => bit c i == 1).map fun i => opened[i]!) == 0) = true := by decide
theorem parity_dependencies :
  dep.all (fun d => xorSum ((range15.filter fun i => bit d i == 1).map fun i => masks[i]!) == 0) = true ∧
  range15.all (fun i => dep.any fun d => bit d i == 1) = true := by decide
theorem rows_tight :
  range15.all (fun i => (range15.map fun j => A i j).sum == 3) = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem scaled_left_inverse :
  range15.all (fun i => range15.all (fun j =>
    (range15.map fun l => K[i]![l]! * A l j).sum == (if i == j then 48 else 0))) = true := by decide
end TIR2V106Data
#print axioms TIR2V106Data.exact_triple_coverage
#print axioms TIR2V106Data.terminal_counts
#print axioms TIR2V106Data.opened_relations
#print axioms TIR2V106Data.parity_dependencies
#print axioms TIR2V106Data.rows_tight
#print axioms TIR2V106Data.scaled_left_inverse
