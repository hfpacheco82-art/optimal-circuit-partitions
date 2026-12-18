import M08V88Graph

open TIR2.V88.Separators
namespace TIR3.ActiveSTPaths

variable {V : Type*}
local notation "Reach" => Relation.ReflTransGen

theorem descend (A : V → V → Prop) (P : V → Prop) (r : V → ℕ)
    (s : V) (step : ∀ x, P x → x ≠ s → ∃ y, P y ∧ A x y ∧ r y < r x)
    (B : ℕ) (x : V) (hx : P x) (hB : r x < B) :
    Reach (Link A (fun v => P v ∧ r v < B)) x s := by
  by_cases e : x = s
  · subst x
    exact .refl
  · obtain ⟨y,hy,hxy,lt⟩ := step x hx e
    have yB := lt.trans hB
    exact (Relation.ReflTransGen.single ⟨⟨hx,hB⟩,⟨hy,yB⟩,hxy⟩).trans
      (descend A P r s step B y hy yB)
termination_by r x

theorem ascend (A : V → V → Prop) (P : V → Prop) (r : V → ℕ)
    (t : V) (top : ∀ x, P x → r x ≤ r t)
    (step : ∀ x, P x → x ≠ t → ∃ y, P y ∧ A x y ∧ r x < r y)
    (B : ℕ) (x : V) (hx : P x) (hB : B < r x) :
    Reach (Link A (fun v => P v ∧ B < r v)) x t := by
  by_cases e : x = t
  · subst x
    exact .refl
  · obtain ⟨y,hy,hxy,lt⟩ := step x hx e
    have yB := hB.trans lt
    have H := top y hy
    exact (Relation.ReflTransGen.single ⟨⟨hx,hB⟩,⟨hy,yB⟩,hxy⟩).trans
      (ascend A P r t top step B y hy yB)
termination_by r t - r x
decreasing_by omega

/-- An active support with an st order and the edge st survives deletion
of any one vertex, keeping the support predicate explicit. -/
theorem connected_after_delete (A : V → V → Prop) (P : V → Prop) (r : V → ℕ)
    (sym : Symmetric A) (inj : Function.Injective r)
    (s t : V) (hs : P s) (ht : P t) (hst : A s t)
    (bot : ∀ x, P x → r s ≤ r x) (top : ∀ x, P x → r x ≤ r t)
    (down : ∀ x, P x → x ≠ s → ∃ y, P y ∧ A x y ∧ r y < r x)
    (up : ∀ x, P x → x ≠ t → ∃ y, P y ∧ A x y ∧ r x < r y)
    (d : V) : Conn A (fun x => P x ∧ x ≠ d) := by
  let Q : V → Prop := fun x => P x ∧ x ≠ d
  change Conn A Q
  have low (x : V) (hx : P x) (h : r x < r d) : Reach (Link A Q) x s := by
    exact link_mono A (fun _ q => ⟨q.1,fun e => (ne_of_lt q.2) (congrArg r e)⟩)
      (descend A P r s down (r d) x hx h)
  have high (x : V) (hx : P x) (h : r d < r x) : Reach (Link A Q) x t := by
    exact link_mono A (fun _ q => ⟨q.1,fun e => (ne_of_gt q.2) (congrArg r e)⟩)
      (ascend A P r t top up (r d) x hx h)
  have side (x : V) (hx : Q x) : r x < r d ∨ r d < r x :=
    lt_or_gt_of_ne (fun h => hx.2 (inj h))
  intro x y hx hy
  by_cases hd : d = s
  · subst d
    have go (x : V) (hx : Q x) := high x hx.1 ((side x hx).resolve_left (not_lt_of_ge (bot x hx.1)))
    exact (go x hx).trans (reach_symm A sym (go y hy))
  · have go (x : V) (hx : Q x) : Reach (Link A Q) x s := by
      rcases side x hx with l|h
      · exact low x hx.1 l
      · have td : t ≠ d := fun e => (not_lt_of_ge (top x hx.1)) (e.symm ▸ h)
        exact (high x hx.1 h).tail ⟨⟨ht,td⟩,⟨hs,Ne.symm hd⟩,sym hst⟩
    exact (go x hx).trans (reach_symm A sym (go y hy))

end TIR3.ActiveSTPaths
#print axioms TIR3.ActiveSTPaths.connected_after_delete
