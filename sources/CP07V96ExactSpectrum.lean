import CP07V96Component

open scoped BigOperators
open Finset

namespace TIR2.CP07.V96
noncomputable section
open Classical
set_option linter.unusedSectionVars false

variable {E L R C : Type*} [Fintype E] [Fintype L] [Fintype R]

theorem sumEffects_map (count : C → ComponentCounts) (cs : List C) (h : cs.Nodup) (z : ℤ) :
    sumEffects (cs.map count) z ↔
      ∃ values : C → ℤ, (∀ c ∈ cs, LocalEffect (count c).left (count c).right (count c).free (values c)) ∧
        z = (cs.map values).sum := by
  induction cs generalizing z with
  | nil => simp [sumEffects]
  | cons c cs ih =>
    have hh := List.nodup_cons.mp h
    change Mink (LocalEffect (count c).left (count c).right (count c).free)
      (sumEffects (cs.map count)) z ↔ _
    constructor
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨values,h₁,h₂⟩ := (ih hh.2 y).mp hy
      let v := Function.update values c x
      have hv (c' : C) (hc' : c' ∈ cs) : v c' = values c' :=
        Function.update_of_ne (by rintro rfl; exact hh.1 hc') _ _
      refine ⟨v,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · simpa [v] using hx
        · simpa only [hv t ht] using h₁ t ht
      · rw [List.map_cons,List.sum_cons,show v c = x by simp [v],h₂]
        congr 1
        exact congrArg List.sum (List.map_congr_left hv).symm
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v c,(cs.map v).sum,hv c (List.mem_cons_self ..), (ih hh.2 _).mpr
        ⟨v,fun t ht => hv t (List.mem_cons_of_mem _ ht),rfl⟩,rfl⟩

variable (p : E → L) (q : E → R) (u : L) (v : R)
variable [Fintype (OverlapComponents p q)]

def globalEffect (H : Finset E) : ℤ := ∑ c, effectAt p q u v H c

theorem globalEffect_iff_spectrum (z : ℤ) :
    (∃ H : Finset E, globalEffect p q u v H = z) ↔
    sumEffects ((Finset.univ.toList : List (OverlapComponents p q)).map (componentCounts p q u v)) z := by
  rw [sumEffects_map _ _ (Finset.nodup_toList _)]
  simp only [Finset.mem_toList,Finset.mem_univ,true_implies,Finset.sum_map_toList]
  constructor
  · rintro ⟨H,h⟩
    exact ⟨_,(simultaneous_effect_iff p q u v _).mp ⟨H,fun _ => rfl⟩,h.symm⟩
  · rintro ⟨values,hv,hz⟩
    obtain ⟨H,hH⟩ := (simultaneous_effect_iff p q u v _).mpr hv
    refine ⟨H,?_⟩
    rw [globalEffect]
    simp_rw [hH]
    exact hz.symm

lemma pieceType_pass (x : L ⊕ R) : pieceType u v x = 2 ↔ x = .inl u ∨ x = .inr v := by
  cases x <;> simp [pieceType]

lemma pieceType_closed (x : L ⊕ R) :
    (pieceType u v x = 0 ∨ pieceType u v x = 1) ↔ x ≠ .inl u ∧ x ≠ .inr v := by
  cases x <;> simp [pieceType] <;> split <;> simp_all

theorem has_activity_exact :
    hasActivity ((Finset.univ.toList : List (OverlapComponents p q)).map (componentCounts p q u v)) = true
      ↔ ¬ ∀ e, p e = u ↔ q e = v := by
  rw [← active_overlap_iff]
  simp only [hasActivity, List.any_eq_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, exists_exists_eq_and]
  have hh (c : OverlapComponents p q) :
      (componentCounts p q u v c).active = true ↔
        (pieceSet p q u v c 2).Nonempty ∧ ((pieceSet p q u v c 0).Nonempty ∨ (pieceSet p q u v c 1).Nonempty) := by
    simp [ComponentCounts.active, componentCounts, Nat.pos_iff_ne_zero, Finset.nonempty_iff_ne_empty]
  simp_rw [hh]
  constructor
  · rintro ⟨c,⟨y,hy⟩,hZ⟩
    obtain ⟨hCy,hTy⟩ := (mem_filter.mp hy).2
    have hZ' : ∃ z, overlapComponent p q z = c ∧
        (pieceType u v z = 0 ∨ pieceType u v z = 1) := by
      rcases hZ with ⟨z,hz⟩|⟨z,hz⟩
      · obtain ⟨hC,hT⟩ := (mem_filter.mp hz).2
        exact ⟨z,hC,Or.inl hT⟩
      · obtain ⟨hC,hT⟩ := (mem_filter.mp hz).2
        exact ⟨z,hC,Or.inr hT⟩
    obtain ⟨z,hC,hT⟩ := hZ'
    obtain ⟨hu,hv⟩ := (pieceType_closed u v z).mp hT
    refine ⟨z,hu,hv,?_⟩
    rcases (pieceType_pass u v y).mp hTy with rfl|rfl
    · exact Or.inl (hC.trans hCy.symm)
    · exact Or.inr (hC.trans hCy.symm)
  · rintro ⟨z,hU,hV,hC⟩
    let c := overlapComponent p q z
    refine ⟨c,?_,?_⟩
    · rcases hC with hC|hC
      · exact ⟨.inl u, mem_filter.mpr ⟨mem_univ _,hC.symm,(pieceType_pass u v _).mpr (Or.inl rfl)⟩⟩
      · exact ⟨.inr v, mem_filter.mpr ⟨mem_univ _,hC.symm,(pieceType_pass u v _).mpr (Or.inr rfl)⟩⟩
    · rcases (pieceType_closed u v z).mpr ⟨hU,hV⟩ with hT|hT
      · exact Or.inl ⟨z,mem_filter.mpr ⟨mem_univ _,rfl,hT⟩⟩
      · exact Or.inr ⟨z,mem_filter.mpr ⟨mem_univ _,rfl,hT⟩⟩

/-- Exact Minkowski sum, with step one exactly when the two passage
supports differ; otherwise the sum contains only the even integers. -/
theorem literal_global_spectrum (z : ℤ) :
    let cs := (Finset.univ.toList : List (OverlapComponents p q)).map (componentCounts p q u v)
    (∃ H : Finset E, globalEffect p q u v H = z) ↔
      if (∀ e, p e = u ↔ q e = v) then EvenI (totalA cs) (totalB cs) z
      else I (totalA cs) (totalB cs) z := by
  dsimp only
  rw [globalEffect_iff_spectrum,sumEffects_closed]
  by_cases h : ∀ e, p e = u ↔ q e = v
  · have hh := (has_activity_exact p q u v).not.mpr (not_not.mpr h)
    simp [h,hh]
  · have hh := (has_activity_exact p q u v).mpr h
    simp [h,hh]

def closedLeft (H : Finset E) : Finset L :=
  univ.filter (fun a => a ≠ u ∧ ((H.filter (p · = a)).card : Bit) = 1)

def closedRight (H : Finset E) : Finset R :=
  univ.filter (fun b => b ≠ v ∧ ((H.filter (q · = b)).card : Bit) = 1)

theorem exact_closed_difference (H : Finset E) :
    globalEffect p q u v H = (closedLeft p u H).card - ((closedRight q v H).card : ℤ) := by
  let Ls := (closedLeft p u H).map (Function.Embedding.inl : L ↪ L ⊕ R)
  let Rs := (closedRight q v H).map (Function.Embedding.inr : R ↪ L ⊕ R)
  have heL (c : OverlapComponents p q) :
      Ls.filter (overlapComponent p q · = c) = rowSelection p q H ∩ pieceSet p q u v c 0 := by
    ext x
    cases x with
    | inl a =>
      simp only [Ls, closedLeft, mem_filter, mem_map, mem_univ, true_and,
        Function.Embedding.inl,Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
        mem_inter, pieceSet,rowSelection,selected,overlap_left,pieceType]
      by_cases hh : a = u <;> simp [hh] <;> tauto
    | inr b => by_cases h : b = v <;> simp [Ls, pieceSet, pieceType,h]
  have heR (c : OverlapComponents p q) :
      Rs.filter (overlapComponent p q · = c) = rowSelection p q H ∩ pieceSet p q u v c 1 := by
    ext x
    cases x with
    | inl a => by_cases h : a = u <;> simp [Rs, pieceSet, pieceType,h]
    | inr b =>
      simp only [Rs, closedRight, mem_filter, mem_map, mem_univ, true_and,
        Function.Embedding.inr,Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right,
        mem_inter, pieceSet,rowSelection,selected,overlap_right,pieceType]
      by_cases hh : b = v <;> simp [hh] <;> tauto
  have HL := Finset.sum_card_fiberwise_eq_card_filter Ls (Finset.univ : Finset (OverlapComponents p q)) (overlapComponent p q)
  have HR := Finset.sum_card_fiberwise_eq_card_filter Rs (Finset.univ : Finset (OverlapComponents p q)) (overlapComponent p q)
  have hl : (∑ c, (rowSelection p q H ∩ pieceSet p q u v c 0).card) = (closedLeft p u H).card := by
    simpa [heL,Ls] using HL
  have hr : (∑ c, (rowSelection p q H ∩ pieceSet p q u v c 1).card) = (closedRight q v H).card := by
    simpa [heR,Rs] using HR
  simp [globalEffect,effectAt,Finset.sum_sub_distrib,← Nat.cast_sum,hl,hr]

theorem literal_closed_difference_spectrum (z : ℤ) :
    let cs := (Finset.univ.toList : List (OverlapComponents p q)).map (componentCounts p q u v)
    (∃ H : Finset E, (closedLeft p u H).card - ((closedRight q v H).card : ℤ) = z) ↔
      if (∀ e, p e = u ↔ q e = v) then EvenI (totalA cs) (totalB cs) z
      else I (totalA cs) (totalB cs) z := by
  simpa only [exact_closed_difference p q u v] using literal_global_spectrum p q u v z


end
end TIR2.CP07.V96
