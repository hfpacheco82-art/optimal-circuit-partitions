import CP07V99Finite
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Count
namespace TIR2.CP07.V99.WB03
local instance : BEq Edge := instBEqOfDecidableEq
def edgesFrom (k s : Nat) (ps : List Group) :=
  (ps.zipIdx s).flatMap fun (g,i) => g.ports.map fun v => (v,k+i)
theorem no_earlier (k s j v : Nat) (ps : List Group) (h : j<s) :
    (edgesFrom k s ps).count (v,k+j)=0 := by
  apply List.count_eq_zero.mpr
  intro hit
  obtain ⟨⟨g,i⟩,hi,hg⟩ := List.mem_flatMap.mp hit
  obtain ⟨w,_,he⟩ := List.mem_map.mp hg
  have E := congrArg Prod.snd he
  have L := (List.mem_zipIdx hi).1
  dsimp at E
  omega
theorem count_at (k s j v : Nat) (ps : List Group) (h : j<ps.length) :
    (edgesFrom k s ps).count (v,k+(s+j))=(ps[j]).ports.count v := by
  induction ps generalizing s j with
  | nil => simp at h
  | cons g gs ih =>
    change ((g.ports.map fun w => (w,k+s)) ++ edgesFrom k (s+1) gs).count _ = _
    rw [List.count_append]
    cases j with
    | zero =>
      simp only [Nat.add_zero,List.getElem_cons_zero]
      rw [no_earlier k (s+1) s v gs (by omega),Nat.add_zero]
      exact List.count_map_of_injective g.ports (fun w : Nat => (w,k+s)) (fun _ _ h => congrArg Prod.fst h) v
    | succ j =>
      have hz : (g.ports.map fun w => (w,k+s)).count (v,k+(s+(j+1)))=0 := by
        apply List.count_eq_zero.mpr
        intro hit
        obtain ⟨w,_,he⟩ := List.mem_map.mp hit
        have E:=congrArg Prod.snd he
        dsimp at E; omega
      rw [hz,Nat.zero_add,show s+(j+1)=s+1+j by omega]
      exact ih (s+1) j (by simpa using h)
theorem boundary_count (ps : List Group) (j : Fin ps.length) (v : Nat) :
    (boundary 3 ps).count (v,3+j.val) = (ps.get j).ports.count v := by
  simpa [edgesFrom,boundary] using count_at 3 0 j v ps j.isLt
abbrev Positions {X : Type*} (ls : List X) (x : X) := {i : Fin ls.length // ls.get i=x}
theorem positions_card {X : Type*} [DecidableEq X] (ls : List X) (x : X) :
    Fintype.card (Positions ls x)=ls.count x := by
  rw [Fintype.card_subtype]
  exact Fin.card_filter_univ_eq_vector_get_eq_count x (⟨ls,rfl⟩ : List.Vector X ls.length)
end TIR2.CP07.V99.WB03
