import TIR3DiamondGraph
import TIR3DiamondParity

open scoped Classical BigOperators
open TIR2.V57.Geometry TIR2.Amigo05.V70 TIR2.V80 TIR2.V88.Separators
open TIR2.CP07.V99.AM11 M06.Bridge
open TIR3.DiamondGraph TIR3.DiamondParity
namespace TIR3.DiamondSignatures
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} {e : E} {u v : V} (L : Labelling G)
variable (uv : u ≠ v) (he : G.ends e = {u,v})
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

abbrev Old (V : Type*) := V × Fin 4
def tag : (Old V ⊕ New) ≃ (VX V × Fin 4) where
  toFun := Sum.elim (fun p => (.inl p.1,p.2)) (fun p => (.inr p.1,p.2))
  invFun p := p.1.elim (fun x => .inl (x,p.2)) (fun x => .inr (x,p.2))
  left_inv := by rintro (⟨_,_⟩|⟨_,_⟩) <;> rfl
  right_inv := by rintro ⟨x,i⟩; cases x <;> rfl

@[simp] theorem tag_inl (p : Old V) : tag (.inl p) = (.inl p.1,p.2) := rfl
@[simp] theorem tag_inr (p : New) : tag (V := V) (.inr p) = (.inr p.1,p.2) := rfl

noncomputable abbrev sig₂ (p : Old V ⊕ New) (f : EX e) : ZMod 2 :=
  signature (expandLabels e u v L uv he) (tag p) f

theorem chart_retained (x : V) (i : Fin 3) (f : {f // f ≠ e}) :
    chart e u L (.inl x) i = Sum.inl f ↔ L.port x i = f.val := by
  change oldEdge e u (L.port x i) x = Sum.inl f ↔ _
  by_cases h : L.port x i = e
  · simp [oldEdge,h,f.property.symm]
  · simp [oldEdge,h,Subtype.ext_iff]

theorem sig_preserved (p : Old V) (f : {f // f ≠ e}) :
    sig₂ L uv he (.inl p) (.inl f) = signature L p f.val := by
  obtain ⟨x,i⟩ := p
  have H : Sum.inl x ∈ (expand e u v L uv he).ends (.inl f) ↔ x ∈ G.ends f.val := by
    change Sum.inl x ∈ (G.ends f.val).map (Function.Embedding.inl : V ↪ VX V) ↔ _
    simp
  unfold sig₂ signature
  simp only [tag_inl,H,expandLabels,chart_retained]

theorem retained_new_zero (p : New) (f : {f // f ≠ e}) :
    sig₂ L uv he (.inr p) (.inl f) = 0 := by
  obtain ⟨x,i⟩ := p
  have H : Sum.inr x ∉ (expand e u v L uv he).ends (.inl f) := by
    change Sum.inr x ∉ (G.ends f.val).map (Function.Embedding.inl : V ↪ VX V)
    simp
  simp [signature,tag,H]

theorem chart_port (x : V) (j : Fin 3) (k : Fin 7) :
    chart e u L (.inl x) j = Sum.inr k ↔ L.port x j = e ∧ (if x = u then 0 else 1) = k := by
  change oldEdge e u (L.port x j) x = Sum.inr k ↔ _
  by_cases h : L.port x j = e <;> simp [oldEdge,h]

theorem old_on_left (p : Old V) :
    sig₂ L uv he (.inl p) (.inr 0) = halfSig L u e p := by
  obtain ⟨x,i⟩ := p
  have H : Sum.inl x ∈ (expand e u v L uv he).ends (.inr (0 : Fin 7)) ↔ x = u := by
    change Sum.inl x ∈ edge u v 0 ↔ _
    simp [edge]
  unfold halfSig
  by_cases hx : x = u
  · subst x
    simp [signature,tag,H,expandLabels,chart_port,he]
  · simp [signature,tag,H,hx]

theorem old_on_right (p : Old V) :
    sig₂ L uv he (.inl p) (.inr 1) = halfSig L v e p := by
  obtain ⟨x,i⟩ := p
  have H : Sum.inl x ∈ (expand e u v L uv he).ends (.inr (1 : Fin 7)) ↔ x = v := by
    change Sum.inl x ∈ edge u v 1 ↔ _
    simp [edge]
  unfold halfSig
  by_cases hx : x = v
  · subst x
    simp [signature,tag,H,expandLabels,chart_port,he,uv.symm]
  · simp [signature,tag,H,hx]

theorem old_on_internal (p : Old V) (k : Fin 7) (h0 : k ≠ 0) (h1 : k ≠ 1) :
    sig₂ L uv he (.inl p) (.inr k) = 0 := by
  obtain ⟨x,i⟩ := p
  have H : Sum.inl x ∉ (expand e u v L uv he).ends (.inr k) := by
    change Sum.inl x ∉ edge u v k
    simp [mem_old,h0,h1]
  simp [signature,tag,H]

theorem new_star (a : Fin 4) (k : Fin 7) :
    sig₂ L uv he (.inr (a,3)) (.inr k) = if a ∈ newEnds k then 1 else 0 := by
  have h : Sum.inr a ∈ (expand e u v L uv he).ends (.inr k) ↔ a ∈ newEnds k := mem_new u v k a
  simp only [signature,tag_inr,h,if_true]

theorem terminal_preserved {q : E} (qe : q ≠ e) (w : V) (p : Old V) :
    halfSig (expandLabels e u v L uv he) (Sum.inl w) (.inl ⟨q,qe⟩) (tag (.inl p)) = halfSig L w q p := by
  obtain ⟨x,i⟩ := p
  have H := sig_preserved L uv he (x,i) ⟨q,qe⟩
  by_cases h : x = w
  · subst x
    simpa only [halfSig,tag_inl,if_true] using H
  · simp [halfSig,tag_inl,h]

theorem terminal_new_zero {q : E} (qe : q ≠ e) (w : V) (p : New) :
    halfSig (expandLabels e u v L uv he) (Sum.inl w) (.inl ⟨q,qe⟩) (tag (.inr p)) = 0 := by
  simp [halfSig,tag]

noncomputable def activating (w : V) : Finset (Old V) :=
  Finset.univ.filter (fun p => halfSig L w e p = 1)

theorem half_as_hit (w : V) (C : Finset (Old V)) :
    ∑ p ∈ C, halfSig L w e p = hit (activating (e := e) L w) C := by
  rw [hit_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h : ∀ b : ZMod 2, b = (if b = 1 then 1 else 0) := by decide
  simpa [activating] using h (halfSig L w e p)

theorem activating_three (hu : u ∈ G.ends e) :
    (activating (e := e) L u).card = 3 := by
  obtain ⟨j,hj⟩ := port_onto L u e ((mem_ports G u e).mpr hu)
  have E : activating (e := e) L u =
      (Finset.univ.filter (fun i : Fin 4 => i.val ≠ j.val)).map ⟨fun i => (u,i),fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨x,i⟩
    by_cases h : x = u
    · subst x
      have H (k : Fin 4) : ((if k = 3 then 1 else if (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j then 0 else 1) : ZMod 2) = 1 ↔ k.val ≠ j.val := by
        exact (by decide : ∀ (k : Fin 4) (j : Fin 3),
          ((if k = 3 then 1 else if (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j then 0 else 1) : ZMod 2) = 1 ↔ k.val ≠ j.val) k j
      simp only [activating,Finset.mem_filter,Finset.mem_univ,true_and,halfSig,if_true,signature,hu,
        ← hj,old_port_mem L u j,(L.port u).injective.eq_iff,H]
      simp [and_comm]
    · simp [activating,halfSig,h,Ne.symm h]
  rw [E,Finset.card_map]
  exact (by decide : ∀ j : Fin 3, (Finset.univ.filter (fun i : Fin 4 => i.val ≠ j.val)).card = 3) j

end TIR3.DiamondSignatures

#print axioms TIR3.DiamondSignatures.sig_preserved
#print axioms TIR3.DiamondSignatures.terminal_preserved
#print axioms TIR3.DiamondSignatures.activating_three
