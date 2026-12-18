import WB03InnerFibres
import WB03KernelBits
import Mathlib.Logic.Equiv.Basic
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
namespace TIR2.CP07.V99.WB03
abbrev PairKey := {p : Fin 3 × Fin 3 // p.1 < p.2}
def keyEdge (k : PairKey) : Edge := (k.val.1.val,k.val.2.val)
theorem keyEdge_injective : Function.Injective keyEdge := by
  intro k j h
  exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
theorem inner_ordered (m : Nat) (e : Edge) (he : e ∈ inner 3 m) : e.1 < e.2 ∧ e.2 < 3 := by
  obtain ⟨j,h,_⟩ := (select_mem' he)
  subst e
  fin_cases j <;> decide
where
  select_mem' {n : Nat} {e : Edge} (he : e ∈ inner 3 n) :
      ∃ (j : Fin (possibleEdges 3).length), (possibleEdges 3).get j = e ∧ n.testBit j = true :=
    (TIR2.CP07.V99.WB03.select_mem n _ _).mp he
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (S : Finset V) (a : Fin 3 ≃ {v : V // v∈S})
def rawPair (k : PairKey) := (ports G (a k.val.1).val ∩ ports G (a k.val.2).val)
theorem pair_inside (k : PairKey) (e : E) (h : e ∈ rawPair G S a k) : e ∈ inside G S := by
  have hn : (a k.val.1).val ≠ (a k.val.2).val :=
    fun h => (ne_of_lt k.property) (a.injective (Subtype.ext h))
  have hg := Finset.mem_inter.mp h
  have H : G.ends e = {(a k.val.1).val,(a k.val.2).val} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨(mem_ports _ _ _).mp hg.1,Finset.singleton_subset_iff.mpr ((mem_ports _ _ _).mp hg.2)⟩
    · simp [G.loopless,hn]
  apply (mem_inside_iff_endpoints G).mpr
  rw [H]
  intro v hv
  rcases Finset.mem_insert.mp hv with h|h
  · exact h ▸ (a k.val.1).property
  · exact (Finset.mem_singleton.mp h) ▸ (a k.val.2).property

theorem physical_pair_unique (e : InnerEdge G S) : ∃! k : PairKey, e.val ∈ rawPair G S a k := by
  obtain ⟨u,v,hn,hends⟩ := Finset.card_eq_two.mp (G.loopless e.val)
  have he (w : V) : w ∈ G.ends e.val ↔ w = u ∨ w = v := by simp [hends]
  have hu := (mem_inside_iff_endpoints G).mp e.property ((he u).mpr (Or.inl rfl))
  have hv := (mem_inside_iff_endpoints G).mp e.property ((he v).mpr (Or.inr rfl))
  let i := a.symm ⟨u,hu⟩
  let j := a.symm ⟨v,hv⟩
  have A : (a i).val = u := by simp [i]
  have B : (a j).val = v := by simp [j]
  have ha (r s : Fin 3) : (a r).val = (a s).val ↔ r=s := ⟨fun h => a.injective (Subtype.ext h),fun h => h ▸ rfl⟩
  have hne : i ≠ j := fun h => hn (A.symm.trans ((congrArg (fun r => (a r).val) h).trans B))
  have spec (k : PairKey) : e.val ∈ rawPair G S a k ↔
      (k.val.1=i ∨ k.val.1=j) ∧ (k.val.2=i ∨ k.val.2=j) := by
    simp only [rawPair,Finset.mem_inter,mem_ports,he,← A,← B,ha]
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨⟨(i,j),h⟩,(spec _).mpr ⟨Or.inl rfl,Or.inr rfl⟩,?_⟩
    intro k hk
    have H := (spec k).mp hk
    have ord := k.property
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  · refine ⟨⟨(j,i),h⟩,(spec _).mpr ⟨Or.inr rfl,Or.inl rfl⟩,?_⟩
    intro k hk
    have H := (spec k).mp hk
    have ord := k.property
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega

noncomputable def physicalKey (e : InnerEdge G S) : PairKey := (physical_pair_unique G S a e).exists.choose
theorem physicalKey_spec (e : InnerEdge G S) (k : PairKey) :
    physicalKey G S a e = k ↔ e.val ∈ rawPair G S a k := by
  have H := (physical_pair_unique G S a e).exists.choose_spec
  constructor
  · intro h
    simpa [← h,physicalKey] using H
  · exact fun h => (physical_pair_unique G S a e).unique H h

def serialKey (m : Nat) (i : Fin (inner 3 m).length) : PairKey :=
  let e := (inner 3 m).get i
  let h := inner_ordered m e (List.get_mem _ _)
  ⟨(⟨e.1,h.1.trans h.2⟩,⟨e.2,h.2⟩),h.1⟩
theorem serialKey_spec (m : Nat) (i : Fin (inner 3 m).length) (k : PairKey) :
    serialKey m i = k ↔ (inner 3 m).get i = keyEdge k := by
  exact keyEdge_injective.eq_iff.symm

noncomputable def keyFibre (k : PairKey) :
    {i // serialKey (physicalModelCode G S a) i = k} ≃ {e // physicalKey G S a e = k} :=
  (Equiv.subtypeEquivRight (fun _ => serialKey_spec _ _ k)).trans
    ((innerFibreEquiv G S a k.val.1 k.val.2 k.property).trans
      { toFun := fun e => ⟨⟨e.val,pair_inside G S a k e.val e.property⟩,(physicalKey_spec G S a _ k).mpr e.property⟩
        invFun := fun e => ⟨e.val.val,(physicalKey_spec G S a _ k).mp e.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

noncomputable def innerOrder : Fin (inner 3 (physicalModelCode G S a)).length ≃ InnerEdge G S :=
  Equiv.ofFiberEquiv (keyFibre G S a)
theorem innerOrder_key (i : Fin (inner 3 (physicalModelCode G S a)).length) :
    physicalKey G S a (innerOrder G S a i) = serialKey (physicalModelCode G S a) i :=
  Equiv.ofFiberEquiv_map _ i
end TIR2.CP07.V99.WB03
