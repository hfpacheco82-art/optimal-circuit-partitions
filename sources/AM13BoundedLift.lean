import AM11V97Attainment
import AM11V97Effect

namespace TIR2.AM13.Article
open TIR2.V88.Separators TIR2.AM11.V97 TIR2.CP07.V96 CP07V97.AM11

noncomputable section
open Classical
set_option linter.unusedSectionVars false

/-- Distinct column tags make the concrete local copies disjoint. -/
def tagMask {K X : Type*} (k : K) (H : Finset X) : Finset (K × X) :=
  H.map ⟨fun x => (k,x), fun _ _ h => congrArg Prod.snd h⟩

theorem tagMask_disjoint {K X : Type*} {k k' : K} (h : k ≠ k') (H H' : Finset X) :
    Disjoint (tagMask k H) (tagMask k' H') := by
  apply Finset.disjoint_left.mpr
  intro p hp h'p
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hp
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp h'p
  exact h ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm)

theorem tagMask_forget {K X : Type*} [DecidableEq X] (k : K) (H : Finset X) :
    (tagMask k H).image Prod.snd = H := by
  ext x
  simp [tagMask]

variable {S K : Type*} [Fintype S] [Fintype K]

/-- Every integer lift has rank at least that of the binary matrix. -/
theorem arbitrary_integer_lift_rank_ge (B : S → K → Bit) (D : S → K → ℤ)
    (h : ∀ s k, (D s k : Bit) = B s k) :
    binaryRowRank B ≤ rowRank (fun s k => (D s k : ℝ)) := by
  have E : (fun s k => (D s k : Bit)) = B := funext fun s => funext (h s)
  have hD := TIR2.CP07.V95.binary_rank_le_real D
  change binaryRowRank (fun s k => (D s k : Bit)) ≤ rowRank (fun s k => (D s k : ℝ)) at hD
  rwa [E] at hD

/-- Article th:lift, including a literal physical mask for every entry,
using the concrete assembled path. Internal arithmetic is in Nat division:
(r+1)/2 = ceil(r/2), (r+3)/4 = ceil(r/4). Distinct column copies have
disjoint labels; there is no assertion of an admissible global signed read. -/
theorem bounded_lift_with_local_paths (B : S → K → Bit) (r : Nat)
    (hr : binaryRowRank B = r) (hrp : 0 < r) :
    let m := (r+3)/4
    let mp : 0 < m := by omega
    let T := pathGraph m
    let P := assembly T (path_pos m mp)
    let L := witnessLabels T (path_pos m mp) (path_connected m) (path_bridge m)
    let N := witnessNbr T (path_pos m mp)
    let sym := glued_symm P
    Fintype.card (PV T) = 2*m+8 ∧
    (∀ D : S → K → ℤ, (∀ s k, (D s k : Bit) = B s k) →
      r ≤ rowRank (fun s k => (D s k : ℝ))) ∧
    ∃ (q : Right L) (D : S → K → ℤ) (H : S → K → Finset (PV T × Fin 4)),
      (∀ s k, |D s k| ≤ ((r+1)/2 : Nat) ∧ (D s k : Bit) = B s k ∧
              literalClosedEffect L N sym q ((tagMask k (H s k)).image Prod.snd) = D s k) ∧
      rowRank (fun s k => (D s k : ℝ)) = r ∧
      (∀ s s' k k', k ≠ k' → Disjoint (tagMask k (H s k)) (tagMask k' (H s' k'))) := by
  let m := (r+3)/4
  have mp : 0 < m := by dsimp [m]; omega
  let T := pathGraph m
  let P := assembly T (path_pos m mp)
  let L := witnessLabels T (path_pos m mp) (path_connected m) (path_bridge m)
  let N := witnessNbr T (path_pos m mp)
  let l := firstPathLeaf m mp
  letI : Nonempty T.edgeSet := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (pathGraph m).edgeSet by rw [path_card_edges]; exact mp)
  dsimp only
  constructor
  · change Fintype.card (PV (pathGraph m)) = 2*m+8
    rw [assembly_card,path_card_edges,path_card_leaves m mp]
  · refine ⟨fun D h => hr ▸ arbitrary_integer_lift_rank_ge B D h,?_⟩
    obtain ⟨D,hD,hrank⟩ := balanced_minimum_rank_lift B
    obtain ⟨_,_,q,_,_,_,_,spec⟩ := literal_effects_spectrum L N (glued_symm P) (glued_irrefl P)
      (assembly_cubic T (path_pos m mp)) (glued_biconn P (path_connected m))
      (assembly_opening T (path_pos m mp) l) (opening_unmarked T (path_pos m mp) l (path_bridge m))
    have cap : (((r+1)/2 : Nat) : ℤ) ≤ 2*(m : ℤ) := by
      exact_mod_cast CP07V97.capacity_sufficient r
    have effects (s : S) (k : K) : ∃ H, literalClosedEffect L N (glued_symm P) q H = D s k := by
      have hb := (hD s k).1
      rw [hr,abs_le] at hb
      apply (spec (D s k)).mpr
      rw [show Fintype.card T.edgeSet = m from path_card_edges m]
      omega
    choose H hH using effects
    refine ⟨q,D,H,fun s k => ⟨?_,(hD s k).2,?_⟩,hrank.trans hr,fun s s' k k' h =>
      tagMask_disjoint h (H s k) (H s' k')⟩
    · simpa only [hr] using (hD s k).1
    · rw [tagMask_forget]
      exact hH s k

#print axioms tagMask_disjoint
#print axioms tagMask_forget
#print axioms arbitrary_integer_lift_rank_ge
#print axioms bounded_lift_with_local_paths
end
end TIR2.AM13.Article
