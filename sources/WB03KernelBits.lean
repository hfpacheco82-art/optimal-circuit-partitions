import CP07V99ConnectivityEncoding
import CP07V99GraphEncoding
namespace TIR2.CP07.V99
open private testBit_mark from CP07V99ConnectivityEncoding
namespace WB03
theorem select_mem {α : Type*} (x : Nat) (ls : List α) (a : α) :
    a ∈ selectBits x ls ↔ ∃ j : Fin ls.length, ls.get j = a ∧ x.testBit j = true := by
  constructor
  · intro h
    obtain ⟨⟨b,i⟩,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨hi,hb⟩ := List.mem_filter.mp hp
    obtain ⟨hlt,he⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hi)
    exact ⟨⟨i,hlt⟩,he,hb⟩
  · rintro ⟨j,rfl,hb⟩
    exact List.mem_map.mpr ⟨(_,j.val),List.mem_filter.mpr
      ⟨List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨j.isLt,rfl⟩),hb⟩,rfl⟩

theorem fold_or (ls : List Nat) (a i : Nat) :
    (ls.foldl (· ||| ·) a).testBit i = true ↔ a.testBit i = true ∨ ∃ b ∈ ls, b.testBit i = true := by
  induction ls generalizing a with
  | nil => simp
  | cons b ls ih => simp [ih,Nat.testBit_or, or_assoc]

theorem bits_spec (ls : List Nat) (i : Nat) : (bits ls).testBit i = true ↔ i ∈ ls := by
  have H (a : Nat) : (ls.foldl (fun u j => u ||| (1 <<< j)) a).testBit i = true ↔
      a.testBit i = true ∨ i ∈ ls := by
    induction ls generalizing a with
    | nil => simp
    | cons b ls ih => simp only [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true,testBit_mark,List.mem_cons,or_assoc]
  simpa [bits] using H 0

theorem indices_spec (ls : List Edge) (v i : Nat) :
    i ∈ indices ls v ↔ ∃ e, ls[i]? = some e ∧ incident v e = true := by
  constructor
  · intro h
    obtain ⟨⟨e,j⟩,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨hj,hi⟩ := List.mem_filter.mp hm
    exact ⟨e,List.mk_mem_zipIdx_iff_getElem?.mp hj,hi⟩
  · rintro ⟨e,he,hi⟩
    exact List.mem_map.mpr ⟨(e,i),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr he,hi⟩,rfl⟩

def encodedFlags (k : Nat) (es : List Edge) (gs : List Group) (x : Nat) :=
  let allE := es ++ boundary k gs
  let outerBits := (List.range gs.length).map fun j => bits (indices allE (k+j))
  (selectBits (x >>> es.length) outerBits).foldl (· ||| ·) (x % 2^es.length)

theorem encodedFlags_spec (k : Nat) (es : List Edge) (gs : List Group) (x i : Nat) :
    (encodedFlags k es gs x).testBit i = true ↔
      (i < es.length ∧ x.testBit i = true) ∨ ∃ j < gs.length,
        x.testBit (es.length+j) = true ∧ ∃ e, (es ++ boundary k gs)[i]? = some e ∧ incident (k+j) e = true := by
  unfold encodedFlags
  rw [fold_or]
  simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
  apply or_congr_right
  constructor
  · rintro ⟨b,hb,hbit⟩
    obtain ⟨j,rfl,hj⟩ := (select_mem ..).mp hb
    refine ⟨j.val,by simpa using j.isLt,by simpa using hj,?_⟩
    apply (indices_spec ..).mp
    apply (bits_spec ..).mp
    simpa using hbit
  · rintro ⟨j,hj,hb,hit⟩
    let l := (List.range gs.length).map fun v => bits (indices (es ++ boundary k gs) (k+v))
    let u : Fin l.length := ⟨j,by simpa [l] using hj⟩
    refine ⟨l.get u,(select_mem _ l _).mpr ⟨u,rfl,by simpa [u] using hb⟩,?_⟩
    simpa [l,u] using (bits_spec _ _).mpr ((indices_spec ..).mpr hit)

end WB03
end TIR2.CP07.V99
