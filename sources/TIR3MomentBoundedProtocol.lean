import TIR3MomentQueryCount

namespace TIR3.MetricMoments
open scoped BigOperators
open TIR2.Walsh
universe u

/-- A deterministic query protocol stopping after at most n answers. -/
inductive BoundedProtocol (J : Type u) : ℕ → Type u
  | stop {n : ℕ} : BoundedProtocol J n
  | step {n : ℕ} (j : J) (next : ℝ → BoundedProtocol J n) : BoundedProtocol J (n+1)

def Protocol.repeatQuery {J : Type u} (j : J) : (n : ℕ) → Protocol J n
  | 0 => .stop
  | n+1 => .step j (fun _ => Protocol.repeatQuery j n)

def BoundedProtocol.padded {J : Type u} (j : J) : {n : ℕ} → BoundedProtocol J n → Protocol J n
  | n, .stop => Protocol.repeatQuery j n
  | _, .step q next => .step q fun a => BoundedProtocol.padded j (next a)

def BoundedProtocol.transcript {J : Type u} (a : J → ℝ) : {n : ℕ} → BoundedProtocol J n → List ℝ
  | _, .stop => []
  | _, .step j next => a j :: BoundedProtocol.transcript a (next (a j))

theorem BoundedProtocol.transcript_eq_of_padded {J : Type u} (dummy : J)
    (a b : J → ℝ) {n : ℕ} (P : BoundedProtocol J n)
    (h : (P.padded dummy).transcript a = (P.padded dummy).transcript b) :
    P.transcript a = P.transcript b := by
  induction n with
  | zero => cases P; rfl
  | succ n IH =>
    cases P with
    | stop => rfl
    | step j next =>
      change a j :: ((next (a j)).padded dummy).transcript a =
        b j :: ((next (b j)).padded dummy).transcript b at h
      obtain ⟨he, ht⟩ := List.cons.inj h
      change a j :: (next (a j)).transcript a = b j :: (next (b j)).transcript b
      rw [← he] at ht ⊢
      exact congrArg (List.cons (a j)) (IH (next (a j)) ht)

/-- The lower bound also covers protocols which may stop early. -/
theorem moment_query_lower_bounded {m k n : ℕ}
    (hn : n < ∑ j ∈ Finset.Icc 1 k, m.choose j)
    (P : BoundedProtocol (Query m k) n) :
    ∃ p q : G m → ℝ, IsLaw p ∧ IsLaw q ∧
      P.transcript (fun s => moment p s.1.val s.2) = P.transcript (fun s => moment q s.1.val s.2) ∧
      ∃ a, 1 ≤ (degreeSupport a).card ∧ (degreeSupport a).card ≤ k ∧ hat p a ≠ hat q a := by
  let dummy : Query m k := (⟨0,Nat.zero_le k⟩,0)
  obtain ⟨p,q,hp,hq,h,hh⟩ := moment_query_lower hn (P.padded dummy)
  exact ⟨p,q,hp,hq,P.transcript_eq_of_padded dummy _ _ h,hh⟩

#print axioms TIR3.MetricMoments.moment_query_lower_bounded
end TIR3.MetricMoments
