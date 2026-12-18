import M08V88Graph
import Mathlib.Data.Finset.Card

namespace TIR3.NonseparatorConnected
open TIR2.V88.Separators
open Relation
variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop)

abbrev Clean (x y : V) := ReflTransGen (fun a b => adj a b ∧ ¬ SplitEdge adj a b) x y
abbrev Exterior (u v x y : V) := ReflTransGen (Link adj (DeleteTwo u v)) x y
def Bad (x y : V) := adj x y ∧ ¬ Clean adj x y

noncomputable def side (u v a : V) : Finset V := by
  classical
  exact
    Finset.univ.filter (fun x => DeleteTwo u v x ∧ Exterior adj u v a x)
noncomputable instance (u v a : V) :
    DecidablePred (fun x => DeleteTwo u v x ∧ Exterior adj u v a x) := Classical.decPred _

theorem mem_side (u v a x : V) :
    x ∈ side adj u v a ↔ DeleteTwo u v x ∧ Exterior adj u v a x := by
  classical
  simp [side]

theorem exterior_closed {u v a x : V} (ha : DeleteTwo u v a)
    (p : Exterior adj u v a x) : DeleteTwo u v x := by
  induction p with
  | refl => exact ha
  | tail _ h _ => exact h.2.1

theorem bad_split {u v : V} (h : Bad adj u v) : SplitEdge adj u v := by
  by_contra hn
  exact h.2 (.single ⟨h.1,hn⟩)

theorem clean_of_no_bad (bc : Biconn adj) (irr : Irreflexive adj) (cub : Cubic adj)
    (h : ∀ x y, ¬ Bad adj x y) : ∀ x y, Clean adj x y := by
  classical
  intro x y
  by_cases eq : x = y
  · subst y; exact .refl
  obtain ⟨a,b,c,ab,ac,bc',ns⟩ := cub x
  have ha : adj x a := (ns a).mpr (.inl rfl)
  have hc : adj x b := (ns b).mpr (.inr (.inl rfl))
  let z := if a = y then c else a
  have xz : x ≠ z := by
    intro hz
    have H : adj x z := (ns z).mpr (by dsimp [z]; split <;> simp_all)
    exact irr x (hz.symm ▸ H)
  have yz : y ≠ z := by
    dsimp [z]; split <;> rename_i hh
    · exact hh ▸ ac
    · exact Ne.symm hh
  have p := bc z x y xz yz
  clear eq yz
  induction p with
  | refl => exact .refl
  | tail _ hk ih =>
    exact ih.trans (by by_contra hn; exact h _ _ ⟨hk.2.2,hn⟩)

theorem split_symm (sym : Symmetric adj) {u v : V} (h : SplitEdge adj u v) : SplitEdge adj v u :=
  ⟨sym h.1,fun c => h.2 (fun x y hx hy =>
    link_mono adj (fun _ hw => ⟨hw.2,hw.1⟩) (c x y ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩))⟩

theorem nonseparator_connected (sym : Symmetric adj) (irr : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) : ∀ x y, Clean adj x y := by
  classical
  apply clean_of_no_bad adj bc irr cub
  intro u₀ v₀ huv
  let Q (n : ℕ) := ∃ u v a, Bad adj u v ∧ DeleteTwo u v a ∧ (side adj u v a).card = n
  have ex : ∃ n, Q n := by
    obtain ⟨a,_,_,_,ha,_⟩ := split_structure adj sym cub bc (bad_split adj huv)
    exact ⟨_,u₀,v₀,a,huv,ha,rfl⟩
  obtain ⟨u,v,a,huv,ha,hcard⟩ := Nat.find_spec ex
  have sp := bad_split adj huv
  obtain ⟨p,q,r,s,hp,hq,hr,hs,Un,Vn,pr,qs,pq,all⟩ := split_structure adj sym cub bc sp
  have aP : Exterior adj u v p a ∨ Exterior adj u v q a := all a ha
  -- Rename the two sides so p is on the chosen, smallest side.
  have contradiction (p q r s : V) (hp : DeleteTwo u v p) (hq : DeleteTwo u v q)
      (hs : DeleteTwo u v s)
      (up : adj u p) (uq : adj u q) (vr : adj v r)
      (pr : Exterior adj u v p r) (pq : ¬ Exterior adj u v p q)
      (all : ∀ x, DeleteTwo u v x → Exterior adj u v p x ∨ Exterior adj u v q x)
      (pa : Exterior adj u v p a) : False := by
    let A := side adj u v a
    have on (z : V) : z ∈ A ↔ DeleteTwo u v z ∧ Exterior adj u v p z := by
      rw [mem_side]
      exact and_congr_right (fun _ => ⟨fun h => pa.trans h,fun h => (reach_symm adj sym pa).trans h⟩)
    have not_q (z : V) (hz : z ∈ A) : ¬ Exterior adj u v q z :=
      fun h => pq (((on z).mp hz).2.trans (reach_symm adj sym h))
    have Astep {z w : V} (hz : z ∈ A) (h : Link adj (DeleteTwo u v) z w) : w ∈ A :=
      (on w).mpr ⟨h.2.1,((on z).mp hz).2.tail h⟩
    have inner (x y : V) (hx : x ∈ A) (hy : y ∈ A) (hxy : adj x y) : Clean adj x y := by
      by_contra hn
      have bad : Bad adj x y := ⟨hxy,hn⟩
      have split := bad_split adj bad
      have hU : DeleteTwo x y u := ⟨fun eq => ((on x).mp hx).1.1 eq.symm,
        fun eq => ((on y).mp hy).1.1 eq.symm⟩
      have hV : DeleteTwo x y v := ⟨fun eq => ((on x).mp hx).1.2 eq.symm,
        fun eq => ((on y).mp hy).1.2 eq.symm⟩
      have qfree {z : V} (h : Exterior adj u v q z) (hz : DeleteTwo u v z) : DeleteTwo x y z :=
        ⟨fun eq => not_q x hx (eq ▸ h),fun eq => not_q y hy (eq ▸ h)⟩
      have qlift {z : V} (h : Exterior adj u v q z) : Exterior adj x y q z := by
        have start : DeleteTwo x y q := qfree .refl hq
        have H : Exterior adj x y q z ∧ Exterior adj u v q z := by
          induction h with
          | refl => exact ⟨.refl,.refl⟩
          | tail _ hw ih =>
            exact ⟨ih.1.tail ⟨qfree ih.2 hw.1,qfree (ih.2.tail hw) hw.2.1,hw.2.2⟩,ih.2.tail hw⟩
        exact H.1
      have outside (z : V) (hz : z ∉ A) : Exterior adj x y u z := by
        by_cases zu : z = u
        · subst z; exact .refl
        by_cases zv : z = v
        · subst z; exact .single ⟨hU,hV,huv.1⟩
        have QQ : Exterior adj u v q z := (all z ⟨zu,zv⟩).resolve_left (fun h => hz ((on z).mpr ⟨⟨zu,zv⟩,h⟩))
        exact (ReflTransGen.single (show Link adj (DeleteTwo x y) u q from ⟨hU,qfree .refl hq,uq⟩)).trans (qlift QQ)
      have exB : ∃ z, DeleteTwo x y z ∧ ¬ Exterior adj x y u z := by
        apply Classical.byContradiction
        intro h
        push_neg at h
        apply split.2
        intro i j hi hj
        exact (reach_symm adj sym (h i hi)).trans (h j hj)
      obtain ⟨b,hb,hub⟩ := exB
      have sub : side adj x y b ⊆ A := by
        intro z hz
        by_cases hza : z ∈ A
        · exact hza
        · exact (hub ((outside z hza).trans (reach_symm adj sym ((mem_side adj x y b z).mp hz).2))).elim
      have less : (side adj x y b).card < A.card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => ((mem_side adj x y b x).mp (eq.symm ▸ hx)).1.1 rfl⟩
      have ge := Nat.find_min' ex (show Q ((side adj x y b).card) from ⟨x,y,b,bad,hb,rfl⟩)
      exact (not_lt_of_ge ge) (hcard ▸ less)
    have pA := (on p).mpr ⟨hp,.refl⟩
    have path : Clean adj p r := by
      have H : ∀ z, Exterior adj u v p z → z ∈ A ∧ Clean adj p z := by
        intro z path
        induction path with
        | refl => exact ⟨pA,.refl⟩
        | tail _ hop ih =>
          exact ⟨Astep ih.1 hop,ih.2.trans (inner _ _ ih.1 (Astep ih.1 hop) hop.2.2)⟩
      exact (H r pr).2
    have up' : ¬ SplitEdge adj u p := fun h =>
      hp.2 (split_edge_matching adj sym irr cub bc sp h).symm
    have rv' : ¬ SplitEdge adj r v := fun h =>
      (exterior_closed adj hp pr).1 (split_edge_matching adj sym irr cub bc
        (split_symm adj sym sp) (split_symm adj sym h)).symm
    exact huv.2 ((ReflTransGen.single ⟨up,up'⟩).trans
      (path.trans (.single ⟨sym vr,rv'⟩)))
  rcases aP with P|P
  · exact contradiction p q r s hp hq hs ((Un p).mpr (.inr (.inl rfl)))
      ((Un q).mpr (.inr (.inr rfl))) ((Vn r).mpr (.inr (.inl rfl))) pr pq all P
  · exact contradiction q p s r hq hp hr ((Un q).mpr (.inr (.inr rfl)))
      ((Un p).mpr (.inr (.inl rfl))) ((Vn s).mpr (.inr (.inr rfl))) qs
      (fun H => pq (reach_symm adj sym H)) (fun x h => (all x h).symm) P

end TIR3.NonseparatorConnected

#print axioms TIR3.NonseparatorConnected.nonseparator_connected
