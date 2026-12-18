import AM13Colour
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

open Finset TIR2.AM13.Colour TIR2.Amigo05.V70
namespace TIR3.LocalSeparatorColours

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

theorem active_map (f : A ↪ B) (w : Fin 4 → A) (i : Fin 3) :
    active (f ∘ w) i = (active w i).map f := by
  have count (a : A) :
      ((row i).filter fun j => (f ∘ w) j = f a) =
      (row i).filter fun j => w j = a := by
    ext j
    simp [f.injective.eq_iff]
  ext b
  constructor
  · intro hb
    obtain ⟨j,hj,hjb⟩ := mem_image.mp (mem_filter.mp hb).1
    change f (w j) = b at hjb
    subst b
    refine mem_map.mpr ⟨w j, mem_filter.mpr ⟨mem_image_of_mem w hj,?_⟩,rfl⟩
    exact (count (w j)) ▸ (mem_filter.mp hb).2
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    obtain ⟨j,hj,he⟩ := mem_image.mp (mem_filter.mp ha).1
    refine mem_filter.mpr ⟨mem_image.mpr ⟨j,hj,congrArg f he⟩,?_⟩
    rw [count]
    exact (mem_filter.mp ha).2

theorem palette_map (f : A ↪ B) (w : Fin 4 → A) :
    palette (f ∘ w) = (palette w).map f := by
  ext b
  simp [palette]

private def PairRule (w : Fin 4 → Fin 3) : Prop :=
    ∀ (i : Fin 3), (palette w).card = 3 → (active w i).card = 3 →
      (∀ j, j ≠ i → (active w j).card ≠ 3) →
        w 3 = w i.castSucc ∧
          ∀ j k : Fin 3, j ≠ i → k ≠ i → j ≠ k →
            active w j = {w k.castSucc} ∧ w k.castSucc ≠ w 3 ∧ w j.castSucc ≠ w k.castSucc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem tuple_rule (a b c d : Fin 3) : PairRule ![a,b,c,d] := by
  unfold PairRule
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem finite_pair_rule (w : Fin 4 → Fin 3) : PairRule w := by
  have he : w = ![w 0,w 1,w 2,w 3] := by
    funext j
    fin_cases j <;> rfl
  exact he.symm ▸ tuple_rule (w 0) (w 1) (w 2) (w 3)

/-- At one tricolour port, a three-colour vertex repeats the star colour
on the omitted corner. The two other ports carry the two distinct
non-repeated colours, one each. The finite check has only local slots;
it does not enumerate networks or partitions. -/
theorem one_tricolour_port (w : Fin 4 → A) (i : Fin 3)
    (hp : (palette w).card = 3) (hi : (active w i).card = 3)
    (only : ∀ j, j ≠ i → (active w j).card ≠ 3) :
    w 3 = w i.castSucc ∧
      ∀ j k : Fin 3, j ≠ i → k ≠ i → j ≠ k →
        active w j = {w k.castSucc} ∧ w k.castSucc ≠ w 3 ∧ w j.castSucc ≠ w k.castSucc := by
  classical
  let z (j : Fin 4) : palette w := ⟨w j,mem_image_of_mem w (mem_univ j)⟩
  let f : (palette w : Type _) ↪ A := Function.Embedding.subtype _
  let e : (palette w : Type _) ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using hp)
  let u := e ∘ z
  have hpal (k : Fin 3) : (active u k).card = (active w k).card := by
    change (active (e.toEmbedding ∘ z) k).card = (active (f ∘ z) k).card
    rw [active_map,active_map,card_map,card_map]
  have hu : (palette u).card = 3 := by
    have hh : (palette u).card = (palette w).card := by
      change (palette (e.toEmbedding ∘ z)).card = (palette (f ∘ z)).card
      rw [palette_map,palette_map,card_map,card_map]
    exact hh.trans hp
  obtain ⟨equal,rest⟩ := finite_pair_rule u i hu ((hpal i).trans hi)
    (fun j hj => by rw [hpal]; exact only j hj)
  refine ⟨congrArg Subtype.val (e.injective equal),?_⟩
  intro j k hj hk hjk
  obtain ⟨h,n₁,n₂⟩ := rest j k hj hk hjk
  refine ⟨?_,?_,?_⟩
  · change active (f ∘ z) j = {f (z k.castSucc)}
    rw [active_map, ← Finset.map_singleton]
    change active (e.toEmbedding ∘ z) j = {e.toEmbedding (z k.castSucc)} at h
    rw [active_map, ← Finset.map_singleton] at h
    have hh : active z j = {z k.castSucc} := Finset.map_injective e.toEmbedding h
    exact congrArg (Finset.map f) hh
  · intro he
    exact n₁ (congrArg e (Subtype.ext he))
  · intro he
    exact n₂ (congrArg e (Subtype.ext he))

end TIR3.LocalSeparatorColours

#print axioms TIR3.LocalSeparatorColours.active_map
#print axioms TIR3.LocalSeparatorColours.one_tricolour_port
