import CP07V99GraphEncoding

open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99
set_option linter.unusedSectionVars false

def triangleCode (b c d : Bool) : Nat := b.toNat + 2*c.toNat + 4*d.toNat
private theorem code_lt (b c d : Bool) : triangleCode b c d < 2 ^ (possibleEdges 3).length := by
  have H : ∀ b c d : Bool, triangleCode b c d < 2 ^ (possibleEdges 3).length := by decide
  exact H b c d

private theorem triangle_left (b c d : Bool) :
    (b = true → (0,1) ∈ inner 3 (triangleCode b c d)) ∧
    (c = true → (0,2) ∈ inner 3 (triangleCode b c d)) ∧
    (d = true → (1,2) ∈ inner 3 (triangleCode b c d)) := by
  have H : ∀ x y z : Bool,
      (x = true → (0,1) ∈ inner 3 (triangleCode x y z)) ∧
      (y = true → (0,2) ∈ inner 3 (triangleCode x y z)) ∧
      (z = true → (1,2) ∈ inner 3 (triangleCode x y z)) := by decide
  exact H b c d

private theorem triangle_census (b c d : Bool) :
    vacant 3 (inner 3 (triangleCode b c d)) =
      (3-(b.toNat+c.toNat),3-(b.toNat+d.toNat),3-(c.toNat+d.toNat)) := by
  have H : ∀ b c d : Bool,
    vacant 3 (inner 3 (triangleCode b c d)) =
      (3-(b.toNat+c.toNat),3-(b.toNat+d.toNat),3-(c.toNat+d.toNat)) := by decide
  exact H b c d

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (S : Finset V)

private theorem ends_pair {x y : V} {e : E} (h : x ≠ y)
    (hx : x ∈ G.ends e) (hy : y ∈ G.ends e) : G.ends e = {x,y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
  · rw [G.loopless]
    simp [h]

noncomputable def adjacentBit (a : Fin 3 ≃ {v : V // v ∈ S}) (i j : Fin 3) : Bool :=
  @decide (QuotientEdge G S (.inl (a i)) (.inl (a j))) (Classical.propDecidable _)

private theorem adjacentBit_iff (a : Fin 3 ≃ {v : V // v ∈ S}) (i j : Fin 3) :
    adjacentBit G S a i j = true ↔ QuotientEdge G S (.inl (a i)) (.inl (a j)) := by
  unfold adjacentBit
  exact Iff.of_eq (@decide_eq_true_eq (QuotientEdge G S (.inl (a i)) (.inl (a j))) (Classical.propDecidable _))

private theorem adjacentBit_symm (a : Fin 3 ≃ {v : V // v ∈ S}) (i j : Fin 3) :
    adjacentBit G S a i j = adjacentBit G S a j i := by
  rw [Bool.eq_iff_iff, adjacentBit_iff, adjacentBit_iff]
  exact ⟨quotient_symm G S,quotient_symm G S⟩

private theorem pairPorts_card (a : Fin 3 ≃ {v : V // v ∈ S}) {i j : Fin 3} (h : i ≠ j) :
    (ports G (a i).val ∩ ports G (a j).val).card = (adjacentBit G S a i j).toNat := by
  have hxy : (a i).val ≠ (a j).val := fun e => h (a.injective (Subtype.ext e))
  have C := cubicPorts_simple G hxy
  have H : (ports G (a i).val ∩ ports G (a j).val).Nonempty ↔
      QuotientEdge G S (.inl (a i)) (.inl (a j)) := by
    constructor
    · rintro ⟨e,he⟩
      have hh := Finset.mem_inter.mp he
      exact ⟨e,_,_,(mem_ports _ _ _).mp hh.1,(mem_ports _ _ _).mp hh.2,
        (quotientVertex_inl_iff _ _).mpr rfl,(quotientVertex_inl_iff _ _).mpr rfl⟩
    · rintro ⟨e,x,y,hxe,hye,hx,hy⟩
      rw [(quotientVertex_inl_iff _ _).mp hx] at hxe
      rw [(quotientVertex_inl_iff _ _).mp hy] at hye
      exact ⟨e,Finset.mem_inter.mpr ⟨(mem_ports _ _ _).mpr hxe,(mem_ports _ _ _).mpr hye⟩⟩
  have HH := (Finset.card_pos (s := ports G (a i).val ∩ ports G (a j).val)).trans
    (H.trans (adjacentBit_iff G S a i j).symm)
  cases hb : adjacentBit G S a i j
  · have H0 : ¬ 0 < (ports G (a i).val ∩ ports G (a j).val).card := by
      intro hk
      have hh := HH.mp hk
      rw [hb] at hh
      contradiction
    change (ports G (a i).val ∩ ports G (a j).val).card = 0
    omega
  · have Hp := HH.mpr hb
    change (ports G (a i).val ∩ ports G (a j).val).card = 1
    omega

private theorem internal_degree (a : Fin 3 ≃ {v : V // v ∈ S}) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hall : ∀ r : Fin 3, r = i ∨ r = j ∨ r = k) :
    (internalPorts G S (a i).val).card =
      (adjacentBit G S a i j).toNat + (adjacentBit G S a i k).toNat := by
  let P (p : Fin 3) := ports G (a p).val
  have ne {p q : Fin 3} (h : p ≠ q) : (a p).val ≠ (a q).val :=
    fun e => h (a.injective (Subtype.ext e))
  have H : internalPorts G S (a i).val = (P i ∩ P j) ∪ (P i ∩ P k) := by
    ext e
    simp only [internalPorts, Finset.mem_inter,Finset.mem_union, P, mem_ports]
    constructor
    · rintro ⟨he,hI⟩
      have hex : ∃ v ∈ G.ends e, v ≠ (a i).val := by
        by_contra! h
        have hsub : G.ends e ⊆ {(a i).val} := fun v hv => Finset.mem_singleton.mpr (h v hv)
        have hC := Finset.card_le_card hsub
        simp [G.loopless] at hC
      obtain ⟨v,hv,hne⟩ := hex
      have hvS := (mem_inside_iff_endpoints G).mp hI hv
      obtain ⟨p,hp⟩ := a.surjective ⟨v,hvS⟩
      have hh := congrArg Subtype.val hp
      rcases hall p with h|h|h
      · exact (hne (by simpa [h] using hh.symm)).elim
      · have hvj : (a j).val = v := h ▸ hh
        exact Or.inl ⟨he,hvj.symm ▸ hv⟩
      · have hvk : (a k).val = v := h ▸ hh
        exact Or.inr ⟨he,hvk.symm ▸ hv⟩
    · rintro (⟨he,hp⟩|⟨he,hp⟩)
      · exact ⟨he,(mem_inside_iff_endpoints G).mpr (by
          rw [ends_pair G (ne hij) he hp]
          intro v hv
          simp at hv
          rcases hv with rfl|rfl
          · exact (a i).property
          · exact (a j).property)⟩
      · exact ⟨he,(mem_inside_iff_endpoints G).mpr (by
          rw [ends_pair G (ne hik) he hp]
          intro v hv
          simp at hv
          rcases hv with rfl|rfl
          · exact (a i).property
          · exact (a k).property)⟩
  have hd : Disjoint (P i ∩ P j) (P i ∩ P k) := by
    apply Finset.disjoint_left.mpr
    intro e h1 h2
    have H1 := Finset.mem_inter.mp h1
    have H2 := Finset.mem_inter.mp h2
    have he := ends_pair G (ne hij) ((mem_ports _ _ _).mp H1.1) ((mem_ports _ _ _).mp H1.2)
    have hk := (mem_ports _ _ _).mp H2.2
    rw [he] at hk
    simp [ne hik,Ne.symm (ne hik),ne hjk,Ne.symm (ne hjk)] at hk
  rw [H,Finset.card_union_of_disjoint hd,pairPorts_card G S a hij,pairPorts_card G S a hik]

noncomputable def physicalModelCode (a : Fin 3 ≃ {v : V // v ∈ S}) : Nat :=
  triangleCode (adjacentBit G S a 0 1) (adjacentBit G S a 0 2) (adjacentBit G S a 1 2)

/-- Every physical three-vertex quotient is admitted by the same enumeration
whose 106 models were checked in CP07.1. No choice of internal edge mask is
assumed: the three internal adjacency bits construct it. -/
theorem physical_models (conn : DeleteConnected G)
    (a : Fin 3 ≃ {v : V // v ∈ S}) :
    ∃ ps : List Group, ∃ q : Fin ps.length ≃ Components G S,
      (∀ j, ps.get j = componentTriple G S a (q j)) ∧
      (inner 3 (physicalModelCode G S a),ps) ∈ models 3 := by
  let b := adjacentBit G S a 0 1
  let c := adjacentBit G S a 0 2
  let d := adjacentBit G S a 1 2
  let m := triangleCode b c d
  refine physical_models_of_internal G S conn a m (code_lt b c d) ?_ ?_
  · intro i j h hQ
    have hT := triangle_left b c d
    have A (u v : Fin 3) := (adjacentBit_iff G S a u v).mpr
    have B {u v : Fin 3} := quotient_symm G S (u := Sum.inl (a u)) (v := Sum.inl (a v))
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (h rfl).elim
      | exact Or.inl (hT.1 (A 0 1 hQ))
      | exact Or.inl (hT.2.1 (A 0 2 hQ))
      | exact Or.inl (hT.2.2 (A 1 2 hQ))
      | exact Or.inr (hT.1 (A 0 1 (B hQ)))
      | exact Or.inr (hT.2.1 (A 0 2 (B hQ)))
      | exact Or.inr (hT.2.2 (A 1 2 (B hQ)))
  · rw [triangle_census,
      internal_degree G S a 0 1 2 (by decide) (by decide) (by decide) (by decide),
      internal_degree G S a 1 0 2 (by decide) (by decide) (by decide) (by decide),
      internal_degree G S a 2 0 1 (by decide) (by decide) (by decide) (by decide),
      adjacentBit_symm G S a 1 0,adjacentBit_symm G S a 2 0,adjacentBit_symm G S a 2 1]

#print axioms physical_models
end TIR2.CP07.V99
