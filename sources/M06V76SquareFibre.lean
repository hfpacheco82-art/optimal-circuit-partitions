import M06V76Square
import M06V75LocalRowsEquilibrium
import M04V58ClosedDiamond

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06.V76.Square
open M06.V75 M06.V77
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)

omit [Fintype V] [DecidableEq V] in
private theorem positive_tag_witness (supp : Finset (Finset V)) (u : Finset V → ℝ)
    (tag : Finset V → CycleTag 4) (t : CycleTag 4)
    (ht : 0 < massAt supp u tag t) : ∃ S ∈ supp, 0 < u S ∧ tag S=t := by
  by_contra! h
  have hh : massAt supp u tag t ≤ 0 := by
    unfold massAt
    apply Finset.sum_nonpos
    intro S hS
    exact le_of_not_gt (fun hp => h S (Finset.mem_filter.mp hS).1 hp (Finset.mem_filter.mp hS).2)
  linarith

theorem square_equilibrium_pairs {r : V → ℝ} (D : CycleEquilibrium G r)
    (hr : ∀ v, 0 < r v) (budget : ∀ S, eligible G S → 6 ≤ cost G r S)
    (noTriangle : ¬ ∃ U : Finset V, U.card = 3 ∧ (inside G U).card = 3)
    (Q : Finset V) (q : Fin 4 → V) (e : Fin 4 → E)
    (hq : Function.Injective q) (ha : Q = Finset.univ.image q)
    (hs : saturated G r Q) (hc : M06.V74.Cycle G Q)
    (ends : ∀ i, G.ends (e i) = {q i,q (i+1)}) :
    ∀ i : Fin 4, ∃ S ∈ D.supports, 0 < D.mass S ∧ Q ∩ S = {q i,q (i+1)} := by
  classical
  have han (i : Fin 4) : q i ∈ Q := by rw [ha]; exact Finset.mem_image_of_mem q (Finset.mem_univ _)
  have classify := equilibrium_labelled_classification G D hr budget (n := 3)
    (Or.inl rfl) ⟨q,hq⟩ e ends Q hs hc ha
  obtain ⟨tag,_,row⟩ :=
    exists_labelled_catalogue D.supports D.mass q (n := 3) (Or.inl rfl) Q han classify
  obtain ⟨a,b⟩ := local_rows G D.supports D.mass D.nonnegative tag q e ends prev4 finish4 start4 row D.unit
  let X := fun j => massAt D.supports D.mass tag (.pair j)
  let Y := fun j => massAt D.supports D.mass tag (.triple j)
  have uniform := pair_triple_uniform X Y a b
  have wt : 6*(∑ v ∈ Q,r v) = 2 := square_weight G r Q hs hc (by
    rw [ha,Finset.card_image_of_injective _ hq,Finset.card_univ]; decide)
  have hsumQ : (∑ v ∈ Q,r v) = r (q 0) + r (q 1) + r (q 2) + r (q 3) := by
    rw [ha,Finset.sum_image (fun x _ y _ h => hq h),Fin.sum_univ_four]
  have hY : Y 0 ≤ 0 := by
    apply le_of_not_gt
    intro hpos'
    have bounds (j : Fin 4) : 6 * (∑ v ∈ Q.erase (q (j+3)),r v) ≤ 1 := by
      have hh : 0 < massAt D.supports D.mass tag (.triple j) := by change 0 < Y j; rw [(uniform j).2]; exact hpos'
      obtain ⟨S,hS,hp,ht⟩ := positive_tag_witness D.supports D.mass tag _ hh
      have satS : saturated G r S := D.sat S hS
      have hcj : ∀ i : Fin 4, onCycle (.triple j) i ↔ i ≠ j+3 :=
        (by decide : ∀ j i : Fin 4, onCycle (.triple j) i ↔ i ≠ j+3) j
      have hI : Q ∩ S = Q.erase (q (j+3)) := by
        ext v
        constructor
        · intro hv
          obtain ⟨hv,hvS⟩ := Finset.mem_inter.mp hv
          have hvQ := hv
          rw [ha] at hv
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
          have hh := (row S hS hp i).mp hvS
          rw [ht,hcj] at hh
          exact Finset.mem_erase.mpr ⟨fun h => hh (hq h),hvQ⟩
        · intro hv
          obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
          have hvQ := hv
          rw [ha] at hv
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
          refine Finset.mem_inter.mpr ⟨hvQ,(row S hS hp i).mpr ?_⟩
          rw [ht,hcj]; exact fun h => hne (congrArg q h)
      have hN : (Q ∩ S).Nonempty := by
        have hmem : onCycle (.triple j) j := by simp [onCycle]
        exact ⟨q j,Finset.mem_inter.mpr ⟨han _,(row S hS hp j).mpr (ht.symm ▸ hmem)⟩⟩
      have hIcard : (Q ∩ S).card = 3 := by
        rw [hI,Finset.card_erase_of_mem (han _),ha,Finset.card_image_of_injective _ hq,Finset.card_univ]
        decide
      have hE := TIR2.V58.inside_card_le_choose G (Q ∩ S)
      rw [hIcard] at hE
      have hE' : (inside G (Q ∩ S)).card ≤ 2 := by
        have hE3 : (inside G (Q ∩ S)).card ≤ 3 := hE
        exact Nat.le_of_not_gt (fun hbad => noTriangle ⟨_,hIcard,by omega⟩)
      have hU := budget _ (union_eligible G Q S hs.1 satS.1 hN)
      have hsub := M06.V73.cost_inter_union G r Q S
      rw [hs.2.2,satS.2.2,M06.V73.cost_count G r (Q ∩ S),hIcard] at hsub
      norm_num at hsub
      rw [← hI]
      have hE'' : ((inside G (Q ∩ S)).card : ℝ) ≤ 2 := by exact_mod_cast hE'
      linarith [Nat.cast_nonneg (α := ℝ) (M06.V73.cross G Q S).card]
    have er (j : Fin 4) := Finset.sum_erase_add (f := r) Q (han j)
    have h₀ := bounds 1
    have h₁ := bounds 2
    have h₂ := bounds 3
    have h₃ := bounds 0
    change 6 * (∑ v ∈ Q.erase (q 0),r v) ≤ 1 at h₀
    change 6 * (∑ v ∈ Q.erase (q 1),r v) ≤ 1 at h₁
    change 6 * (∑ v ∈ Q.erase (q 2),r v) ≤ 1 at h₂
    change 6 * (∑ v ∈ Q.erase (q 3),r v) ≤ 1 at h₃
    linarith [er 0,er 1,er 2,er 3]
  intro j
  have hh : 0 < massAt D.supports D.mass tag (.pair j) := by change 0 < X j; rw [(uniform j).1]; linarith
  obtain ⟨S,hS,hp,ht⟩ := positive_tag_witness D.supports D.mass tag _ hh
  refine ⟨S,hS,hp,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨hv,hvS⟩ := Finset.mem_inter.mp hv
    rw [ha] at hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    have hh := (row S hS hp i).mp hvS
    rw [ht] at hh
    simpa only [onCycle,Finset.mem_insert,Finset.mem_singleton,hq.eq_iff] using hh
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    intro hv
    rcases hv with rfl|rfl
    · exact Finset.mem_inter.mpr ⟨han _,(row S hS hp _).mpr (ht.symm ▸ (Or.inl rfl : onCycle (.pair j) j))⟩
    · exact Finset.mem_inter.mpr ⟨han _,(row S hS hp _).mpr (ht.symm ▸ (Or.inr rfl : onCycle (.pair j) (j+1)))⟩

#print axioms M06.V76.Square.square_equilibrium_pairs

theorem square_equilibrium_obstruction {r : V → ℝ} (D : CycleEquilibrium G r)
    (hr : ∀ v, 0 < r v) (budget : ∀ S, eligible G S → 6 ≤ cost G r S)
    (noTriangle : ¬ ∃ U : Finset V, U.card = 3 ∧ (inside G U).card = 3)
    (Q : Finset V) (q : Fin 4 → V) (s : Fin 4 → E)
    (hq : Function.Injective q) (ha : Q = Finset.univ.image q)
    (hs : saturated G r Q) (hc : M06.V74.Cycle G Q)
    (ends : ∀ i, G.ends (s i) = {q i,q (i+1)}) : False := by
  classical
  have hext (i : Fin 4) : ∃ e : E, ∃ x : V, x ∉ Q ∧ G.ends e = {q i,x} := by
    have hQ : q i ∈ Q := by rw [ha]; exact Finset.mem_image_of_mem q (Finset.mem_univ _)
    have hdeg := hc _ hQ
    let P := ports G (q i)
    let L := inside G Q ∩ ports G (q i)
    have hcardP : P.card = 3 := G.cubic _
    have hcardL : L.card = 2 := hdeg
    have hex : (P \ L).Nonempty := Finset.sdiff_nonempty.mpr (by
      intro h
      have hh := Finset.card_le_card h
      rw [hcardP,hcardL] at hh
      omega)
    obtain ⟨e,he⟩ := hex
    obtain ⟨heP,heL⟩ := Finset.mem_sdiff.mp he
    have hp : q i ∈ G.ends e := (mem_ports G _ _).mp heP
    have hqc := Finset.card_erase_of_mem hp
    rw [G.loopless] at hqc
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hqc
    have hf : G.ends e = {q i,x} := by
      rw [← hx,Finset.insert_erase hp]
    have hn : x ∉ Q := by
      intro h
      apply heL
      exact Finset.mem_inter.mpr ⟨(mem_inside_iff_endpoints G).mpr (by
        rw [hf]
        exact Finset.insert_subset_iff.mpr ⟨hQ,Finset.singleton_subset_iff.mpr h⟩),heP⟩
    exact ⟨e,x,hn,hf⟩
  choose e x hx hxe using hext
  choose R hR hp hI using square_equilibrium_pairs G D hr budget noTriangle Q q s hq ha hs hc ends
  exact square_side_obstruction G r hr budget noTriangle Q q x s e R hq ha hs hc hx ends hxe
    (fun i => D.sat _ (hR i)) hI

#print axioms M06.V76.Square.square_equilibrium_obstruction
end M06.V76.Square
