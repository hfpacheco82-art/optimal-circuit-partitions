import TIR3NetworkLocalChart

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced

open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree

namespace TIR3.DoubleCharge

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}

def atVertex (C : Finset (V × Fin 4)) (v : V) : Finset (V × Fin 4) :=
  C.filter (fun p => p.1 = v)

theorem occ_star (L L' : Labelling G) (v : V) :
    pointPerm L L' (v,3) = (v,3) := by
  change (v, occurrenceIndexPerm L L' v 3) = (v,3)
  rw [show (3 : Fin 4) = (finSumFinEquiv (m:=3) (n:=1) (.inr 0)) from rfl]
  simp [occurrenceIndexPerm]

theorem reindex_local (L L' : Labelling G) (C : Finset (V × Fin 4)) (v : V) :
    atVertex (relabel L L' C) v = relabel L L' (atVertex C v) := by
  dsimp only [atVertex,relabel]
  rw [Finset.filter_map]
  rfl

theorem reindex_star (L L' : Labelling G) (C : Finset (V × Fin 4)) (v : V) :
    (v,3) ∈ relabel L L' C ↔ (v,3) ∈ C := by
  rw [← occ_star L L' v]
  exact ⟨fun h => by simpa only [relabel, Finset.mem_map_equiv, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using h, fun h => Finset.mem_map.mpr ⟨(v,3),
        (occ_star L L' v) ▸ h,rfl⟩⟩

private theorem double_table : ∀ k : Fin 16, (bit k 3 = 1 ∧
    (bit k 0 + bit k 1 + bit k 2 + bit k 3) = 2) ↔
      (k = 9 ∨ k = 10 ∨ k = 12) := by decide

private theorem price_double : ∀ k : Fin 16, (k = 9 ∨ k = 10 ∨ k = 12) → price k = 2 := by decide

theorem bits_card (C : Finset (V × Fin 4)) (v : V) :
    (∑ j : Fin 4, bit (maskSubset C v) j.val) = (atVertex C v).card := by
  classical
  simp_rw [bit_maskSubset]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let e : Fin 4 ↪ V × Fin 4 := ⟨fun j => (v,j), fun _ _ h => congrArg Prod.snd h⟩
  have H : ((Finset.univ.filter fun j => (v,j) ∈ C).map e) = atVertex C v := by
    ext ⟨w,j⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, atVertex]
    constructor
    · rintro ⟨k,h,E⟩
      change (v,k) = (w,j) at E
      cases E
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨j,h,rfl⟩
  rw [← H,Finset.card_map]
  rfl

theorem double_iff_physical (C : Finset (V × Fin 4)) (v : V) :
    (maskSubset C v = 9 ∨ maskSubset C v = 10 ∨ maskSubset C v = 12) ↔
      ((v,3) ∈ C ∧ (atVertex C v).card = 2) := by
  rw [← double_table, ← bits_card, Fin.sum_univ_four]
  change ((bit (maskSubset C v) (3 : Fin 4).val = 1) ∧
    (bit (maskSubset C v) (0 : Fin 4).val + bit (maskSubset C v) (1 : Fin 4).val +
      bit (maskSubset C v) (2 : Fin 4).val + bit (maskSubset C v) (3 : Fin 4).val = 2)) ↔ _
  simp only [bit_maskSubset]
  by_cases h : (v,3) ∈ C <;> simp [h]

theorem no_tight_edge (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (hne : ∀ i, (C i).Nonempty)
    (closed : ∀ i f, ∑ p ∈ C i, signature L p f = 0)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v f, f ∈ ports G v → 1 ≤ mass L C z v f)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1)
    (bc : Biconn (Adjacent G)) (i : I) (hi : 0 < z i) (v : V)
    (hd : (v,3) ∈ C i ∧ (atVertex (C i) v).card = 2)
    (e : E) (s t : V) (st : s ≠ t) (he : G.ends e = {s,t})
    (htight : mass L C z s e = 1) :
    active L s e (C i) = 0 := by
  classical
  obtain ⟨ell,o,hl,hr,_⟩ := exists_bipolar_open_full st he bc
  let L' := toLabelling ell
  have D : ((v,3) ∈ relabel L L' (C i) ∧ (atVertex (relabel L L' (C i)) v).card = 2) :=
    ⟨(reindex_star _ _ _ _).mpr hd.1, by rw [reindex_local,relabel,Finset.card_map]; exact hd.2⟩
  have h2 := price_double _ ((double_iff_physical _ _).mpr D)
  have cost := (TIR3.PhysicalTightness.transport_physical L C z e s t st he ell o hl hr
    hne closed hz hcov hodd htight opt).2 i hi
  have le := Finset.single_le_sum (s := Finset.univ)
    (f := fun w => (price (maskSubset (relabel L L' (C i)) w) : ℝ))
    (fun w _ => Nat.cast_nonneg _) (Finset.mem_univ v)
  unfold active
  split_ifs with h
  · have act : active L s e (C i) = 1 := if_pos h
    change (∑ w, (price (maskSubset (relabel L L' (C i)) w) : ℝ)) = _ at cost
    change (price (maskSubset (relabel L L' (C i)) v) : ℝ) ≤
      ∑ w, (price (maskSubset (relabel L L' (C i)) w) : ℝ) at le
    rw [h2,cost,act] at le
    norm_num at le
  · rfl

end TIR3.DoubleCharge

#print axioms TIR3.DoubleCharge.double_iff_physical
#print axioms TIR3.DoubleCharge.no_tight_edge
