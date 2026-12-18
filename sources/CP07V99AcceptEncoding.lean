import CP07V99ConnectivityEncoding
import CP07V99ComponentEncoding

open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99

theorem no_delete_of_three_deletions {n : Nat} {es : List Edge}
    (hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hd : ∀ d < 3, InRangeCut n es d) :
    InRangeCut n es n := by
  intro U ⟨x,hx⟩ hu ⟨y,hy,hyn⟩
  let d := if 0 ≠ x ∧ 0 ≠ y then 0 else if 1 ≠ x ∧ 1 ≠ y then 1 else 2
  have H : d < 3 ∧ d ≠ x ∧ d ≠ y := by unfold d; split_ifs <;> omega
  have hsub : U.erase d ⊆ (Finset.range n).erase d := by
    intro i hi
    have hh := Finset.mem_erase.mp hi
    exact Finset.mem_erase.mpr ⟨hh.1,(Finset.mem_erase.mp (hu hh.2)).2⟩
  obtain ⟨e,he,h1,h2,hh⟩ := hd d H.1 (U.erase d)
    ⟨x,Finset.mem_erase.mpr ⟨H.2.1.symm,hx⟩⟩ hsub
    ⟨y,Finset.mem_erase.mpr ⟨H.2.2.symm,(Finset.mem_erase.mp hy).2⟩,fun h => hyn (Finset.mem_erase.mp h).2⟩
  have hmErase {i : Nat} (hi : i ≠ d) : i ∈ U.erase d ↔ i ∈ U := by simp [hi]
  have hr' : e.1 ∈ U.erase d ↔ e.1 ∈ U := hmErase h1
  have hr'' : e.2 ∈ U.erase d ↔ e.2 ∈ U := hmErase h2
  rw [hr',hr''] at hh
  exact ⟨e,he,ne_of_lt (hr e he).1,ne_of_lt (hr e he).2,hh⟩

theorem accepts_three_of_delete_cuts {es : List Edge} {gs : List Group}
    (hr : ∀ e ∈ es ++ boundary 3 gs, e.1 < 3+gs.length ∧ e.2 < 3+gs.length)
    (hd : ∀ d < 3, InRangeCut (3+gs.length) (es ++ boundary 3 gs) d) :
    accepts 3 es gs = true := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  exact ⟨connected_of_cut _ _ _ (by omega) hr (no_delete_of_three_deletions hr hd),
    fun d h => connected_of_cut _ _ _ (by omega) hr (hd d h)⟩

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Pull a numeric cut back to the component quotient, then use an actual
quotient edge crossing it. Only distinct endpoints need have a serial edge. -/
theorem serial_delete_cut (G : Network V E) (S : Finset V) (conn : DeleteConnected G)
    {n : Nat} (i : Fin n ≃ QuotientVertex G S)
    (d : Fin n) (a : {v : V // v ∈ S}) (ha : i d = Sum.inl a)
    (es : List Edge)
    (hs : ∀ (u v : Fin n), u ≠ v → QuotientEdge G S (i u) (i v) →
      (u.val,v.val) ∈ es ∨ (v.val,u.val) ∈ es) :
    InRangeCut n es d.val := by
  intro U ⟨x,hx⟩ hsub ⟨y,hy,hyn⟩
  let Q : Set (QuotientVertex G S) := {w | (i.symm w).val ∈ U}
  have Qmem (u : Fin n) : i u ∈ Q ↔ u.val ∈ U := by simp [Q]
  have hn : i d ∉ Q := fun h => (Finset.mem_erase.mp
    (hsub ((Qmem d).mp h))).1 rfl
  have hxlt := Finset.mem_range.mp (Finset.mem_erase.mp (hsub hx)).2
  have hylt := Finset.mem_range.mp (Finset.mem_erase.mp hy).2
  have hyn' : i ⟨y,hylt⟩ ≠ i d := fun h =>
    (Finset.mem_erase.mp hy).1 (congrArg Fin.val (i.injective h))
  obtain ⟨u,v,hu,hv,hvd,he⟩ := quotient_delete_connected G S conn a Q
    (by simpa only [ha] using hn) ⟨i ⟨x,hxlt⟩,(Qmem _).mpr hx⟩
    ⟨i ⟨y,hylt⟩,by simpa only [ha] using hyn',fun h => hyn ((Qmem _).mp h)⟩
  obtain ⟨j,rfl⟩ := i.surjective u
  obtain ⟨k,rfl⟩ := i.surjective v
  have hj : j.val ≠ d.val := fun H => hn ((Fin.ext H : j = d) ▸ hu)
  have hk : k.val ≠ d.val := fun H => hvd (by rw [show k = d from Fin.ext H,ha])
  have hjk : j ≠ k := fun H => hv (H ▸ hu)
  obtain h|h := hs j k hjk he
  · exact ⟨(j.val,k.val),h,hj,hk,Or.inl ⟨(Qmem _).mp hu,fun ht => hv ((Qmem _).mpr ht)⟩⟩
  · exact ⟨(k.val,j.val),h,hk,hj,Or.inr ⟨(Qmem _).mp hu,fun ht => hv ((Qmem _).mpr ht)⟩⟩

#print axioms accepts_three_of_delete_cuts
#print axioms serial_delete_cut
end TIR2.CP07.V99
