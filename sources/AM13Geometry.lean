import AM13SplitTree
import AM11V98PhysicalFinal

open scoped BigOperators symmDiff
open Classical
open TIR2.V88.Separators TIR2.CP07.V96 TIR2.Amigo05.V70 TIR2.V57.Geometry
namespace TIR2.AM13.Tree
noncomputable section
set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj) (L : SideLabels M)
variable (N : Numbering (adj := adj)) (sym : Symmetric adj) (irr : Irreflexive adj)
variable (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
variable (ho : ∀ i, ¬ Ends (M := M) s t i)

abbrev CutLink (C : Finset I) (b c : I → Bool) : Prop :=
  ∃ i, i ∉ C ∧ quotientAdj L i b c

include sym irr cub bc hs ho in
theorem quotient_cut_iff (C : Finset I) (x y : Copy L) :
    Relation.ReflTransGen (CutLink M L C) x.bits y.bits ↔ trim C x.bits = trim C y.bits := by
  constructor
  · have H (b c : I → Bool) (h : Relation.ReflTransGen (CutLink M L C) b c) :
        trim C b = trim C c := by
      induction h with
      | refl => rfl
      | tail _ he ih =>
        rw [ih]
        obtain ⟨i,hi,u,v,rfl,rfl,huv⟩ := he
        exact trim_eq_iff.mpr (fun j hj => aux_other_bits L (i:=i) (j:=j) (fun e => hi (e ▸ hj)) huv)
    exact H _ _
  · intro h
    have H := mixed_reach_of_mask L C (trim_eq_iff.mp h)
      (enlarge_connected_of_open L sym irr cub bc hs ho x y)
    clear h
    induction H with
    | refl => exact .refl
    | tail _ he ih =>
      rcases he with he | ⟨i,hi,huv⟩
      · exact he.1.2 ▸ ih
      · exact ih.tail ⟨i,hi,_,_,rfl,rfl,huv⟩

def rootSeam (x : Copy L) (A B : Finset I) : Prop :=
  ∃ i ∈ A ∆ B, Relation.ReflTransGen (CutLink M L (A ∩ B)) x.bits (bridgeCopy L i false).bits

include sym irr cub bc hs ho in
theorem root_seam_iff (x : Copy L) (A B : Finset I) :
    rootSeam M L x A B ↔
      0 < regionNumber M L A B (trim (A ∩ B) x.bits) := by
  classical
  rw [regionNumber, Finset.card_pos]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,
      ((quotient_cut_iff M L sym irr cub bc hs ho (A ∩ B) x (bridgeCopy L i false)).mp h).symm⟩⟩
  · rintro ⟨i,hi⟩
    rcases Finset.mem_filter.mp hi with ⟨hi,hh⟩
    exact ⟨i,hi,(quotient_cut_iff M L sym irr cub bc hs ho (A ∩ B) x (bridgeCopy L i false)).mpr hh.symm⟩

/-- All conclusions of th:geometry for the actual common opening, with
the criterion stated as reachability after deleting the shared split edges. -/
theorem geometry_of_opening :
    ∃ x y : Copy L, x.orig = s ∧ y.orig = t ∧ x.bits = y.bits ∧
      (∀ A : Finset I, ∀ j : Fin 3, N.nbr s j = t →
        ∀ c : SelectIndex M L A, flagAt (allColumn N sym c s) j = true ↔ c = cell M L A x) ∧
      let P := physicalPartition M L N sym irr cub bc hs ho x
      (∀ A B, CP07V98.radius (P A) (P B) = (2 * (A ∆ B).card : ℝ)) ∧
      (∀ A B C, CP07V98.radius (P A) (P B) + CP07V98.radius (P B) (P C) -
        CP07V98.radius (P A) (P C) = (4 * ((A ∆ B) ∩ (B ∆ C)).card : ℝ)) ∧
      (∀ A B, (P A).passage ≠ (P B).passage ↔ rootSeam M L x A B) ∧
      (∀ A B (z : ℤ),
        (∃ H : Finset (V × Fin 4), (P A).count H - (P B).count H = (z : ℝ)) ↔
          if rootSeam M L x A B then
            TIR2.CP07.V96.I (2*(A ∆ B).card) (2*(A ∆ B).card) z
          else EvenI (2*(A ∆ B).card) (2*(A ∆ B).card) z) ∧
      Function.Injective P := by
  classical
  obtain ⟨x,y,hx,hy,hxy,hop,hrad,hchange⟩ := physical_family_of_opening M L N sym irr cub bc hs ho
  refine ⟨x,y,hx,hy,hxy,hop,hrad,physical_family_debt M L N sym irr cub bc hs ho x,?_,?_,?_⟩
  · exact fun A B => (hchange A B).trans (root_seam_iff M L sym irr cub bc hs ho x A B).symm
  · intro A B z
    have spec := physical_family_spectrum M L N sym irr cub bc hs ho x A B z
    dsimp only at spec
    by_cases h : rootSeam M L x A B
    · simpa only [if_pos h, if_pos ((root_seam_iff M L sym irr cub bc hs ho x A B).mp h)] using spec
    · simpa only [if_neg h, if_neg (fun H => h ((root_seam_iff M L sym irr cub bc hs ho x A B).mpr H))] using spec
  · intro A B h
    have E := hrad A B
    rw [h,CP07V98.radius_self] at E
    have D : (A ∆ B).card = 0 := by exact_mod_cast (show ((A ∆ B).card : ℝ) = (0:ℝ) by linarith)
    exact (symmDiff_eq_bot.mp (Finset.card_eq_zero.mp D))

#print axioms quotient_cut_iff
#print axioms geometry_of_opening
end
end TIR2.AM13.Tree
