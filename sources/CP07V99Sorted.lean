import CP07V99Triples

open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge

namespace TIR2.CP07.V99

theorem orderedFrom_drop {as gs : List Group} (i : Nat)
    (h : OrderedFrom (gs.drop i) as) : OrderedFrom gs as := by
  cases as with
  | nil => trivial
  | cons g as =>
    obtain ⟨j,hj,h⟩ := h
    refine ⟨i+j,?_,?_⟩
    · simpa [List.getElem?_drop,Nat.add_comm] using hj
    · simpa [List.drop_drop] using h

theorem orderedFrom_replicate {g : Group} {gs as : List Group}
    (h : OrderedFrom gs as) (n : Nat) :
    OrderedFrom (g :: gs) (List.replicate n g ++ as) := by
  induction n with
  | zero =>
    exact orderedFrom_drop 1 (gs := g::gs) (by simpa using h)
  | succ n ih =>
    refine ⟨0,rfl,?_⟩
    simpa using ih

def orderBy (gs xs : List Group) : List Group :=
  gs.flatMap fun g => List.replicate (xs.count g) g

theorem orderBy_ordered (gs xs : List Group) : OrderedFrom gs (orderBy gs xs) := by
  induction gs with
  | nil => trivial
  | cons g gs ih => exact orderedFrom_replicate ih (xs.count g)

theorem orderBy_count {gs : List Group} (h : gs.Nodup) (xs : List Group) (x : Group) :
    (orderBy gs xs).count x = if x ∈ gs then xs.count x else 0 := by
  induction gs with
  | nil => simp [orderBy]
  | cons g gs ih =>
    rw [List.nodup_cons] at h
    simp only [orderBy,List.flatMap_cons,List.count_append]
    change (List.replicate (xs.count g) g).count x + (orderBy gs xs).count x = _
    rw [ih h.2]
    by_cases hI : x = g
    · subst g
      simp [h.1,List.count_replicate]
    · simp [hI,Ne.symm hI,List.count_replicate]

theorem orderBy_perm {gs xs : List Group} (hn : gs.Nodup)
    (hx : ∀ x ∈ xs, x ∈ gs) : (orderBy gs xs).Perm xs := by
  rw [List.perm_iff_count]
  intro x
  have H (l : List Group) :
      @List.count Group instBEqOfDecidableEq x l = l.count x := by
    calc
      _ = l.countP (fun y => @BEq.beq Group instBEqOfDecidableEq y x) :=
        @List.count_eq_countP Group instBEqOfDecidableEq x l
      _ = l.countP (fun y => y == x) := by
        apply List.countP_congr
        intro y _
        exact (@beq_iff_eq Group instBEqOfDecidableEq _ _ _).trans beq_iff_eq.symm
      _ = _ := List.count_eq_countP.symm
  rw [H,H,orderBy_count hn]
  split_ifs with h
  · rfl
  · have H' : x ∉ xs := fun hx' => h (hx x hx')
    exact (List.count_eq_zero.mpr H').symm

theorem groupCensus_perm {as bs : List Group} (h : as.Perm bs) :
    groupCensus as = groupCensus bs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [groupCensus,ih]
  | swap _ _ _ => simp [groupCensus,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  | trans _ _ i j => exact i.trans j

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (S : Finset V)

theorem physicalTriples_serialOrder (conn : DeleteConnected G)
    (a : Fin 3 ≃ {v : V // v ∈ S}) :
    ∃ ps : List Group, OrderedFrom groups ps ∧ ps.Perm (physicalTriples G S a) ∧
      groupCensus ps =
      (3 - (internalPorts G S (a 0).val).card,
       3 - (internalPorts G S (a 1).val).card,
       3 - (internalPorts G S (a 2).val).card) := by
  let ps := orderBy groups (physicalTriples G S a)
  have H := orderBy_perm (by decide : groups.Nodup) (physicalTriples_supported G S conn a)
  exact ⟨ps,orderBy_ordered _ _,H,(groupCensus_perm H).trans (physicalTriples_exact G S a)⟩

end TIR2.CP07.V99
