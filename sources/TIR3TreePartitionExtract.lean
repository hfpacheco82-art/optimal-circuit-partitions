import TIR3RegionFamily

open scoped BigOperators Classical
open TIR2.V88.Separators

namespace TIR3.TreePartitionExtract
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (G : SimpleGraph V) (R : I → V → Prop)
local notation "Reach" => Relation.ReflTransGen

def Covers (P : Finset I) (v : V) : Prop := ∃ i ∈ P, R i v

def Separate (P : Finset I) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, ∀ v, R i v → R j v → i = j

def Partition (P : Finset I) : Prop :=
  Separate R P ∧ ∀ v, Covers R P v

noncomputable def atCell (z : I → ℝ) (v : V) : ℝ := ∑ i, if R i v then z i else 0

theorem crossing (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) {u v : V}
    (eq : atCell R z u = atCell R z v) (j : I) (hj : 0 < z j) (ju : R j u) (jv : ¬R j v) :
    ∃ i, 0 < z i ∧ R i v ∧ ¬R i u := by
  by_contra! h
  have le (i : I) : (if R i v then z i else 0) ≤ if R i u then z i else 0 := by
    by_cases v' : R i v <;> by_cases u' : R i u <;> simp [v',u',hz]
    exact le_of_not_gt (fun k => u' (h i k v'))
  have H := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => le i)
    ⟨j,Finset.mem_univ _,by simpa only [if_neg jv,if_pos ju] using hj⟩
  exact (ne_of_lt H) eq.symm

theorem deleted_reach {K : V → Prop} {u v a b : V} (missing : ¬ K v)
    (p : Reach (Link G.Adj K) a b) :
    (G \ SimpleGraph.fromEdgeSet {s(u,v)}).Reachable a b := by
  induction p with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail x y _ h ih =>
    apply ih.trans
    have H : (G \ SimpleGraph.fromEdgeSet {s(u,v)}).Adj x y := by
      refine ⟨h.2.2,?_⟩
      intro A
      have E : s(x,y) = s(u,v) := (show s(x,y) ∈ ({s(u,v)} : Set (Sym2 V)) from A.1)
      rcases Sym2.eq_iff.mp E with ⟨_,rfl⟩ | ⟨rfl,_⟩
      · exact missing h.2.1
      · exact missing h.1
    exact H.reachable

theorem disjoint_across (ac : G.IsAcyclic) {u v : V} (uv : G.Adj u v)
    {A B : V → Prop} (ca : Conn G.Adj A) (cb : Conn G.Adj B)
    (au : A u) (av : ¬ A v) (bu : ¬ B u) (bv : B v) :
    ∀ x, A x → B x → False := by
  intro x ax bx
  have bridge := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ac) uv
  have p := deleted_reach G (u := u) (v := v) av (ca u x au ax)
  have r := deleted_reach G (u := v) (v := u) bu (cb x v bx bv)
  have q : (G \ SimpleGraph.fromEdgeSet {s(u,v)}).Reachable x v := by
    rwa [Sym2.eq_swap] at r
  exact bridge.2 (p.trans q)

theorem conn_union (sym : Symmetric G.Adj) {A B : V → Prop} {u v : V}
    (ca : Conn G.Adj A) (cb : Conn G.Adj B)
    (au : A u) (bv : B v) (uv : G.Adj u v) : Conn G.Adj (fun x => A x ∨ B x) := by
  have cross (x y : V) (hx : A x) (hy : B y) :
      Reach (Link G.Adj (fun x => A x ∨ B x)) x y :=
    (link_mono G.Adj (fun _ => Or.inl) (ca x u hx au)).trans
      ((Relation.ReflTransGen.single ⟨Or.inl au,Or.inr bv,uv⟩).trans
        (link_mono G.Adj (fun _ => Or.inr) (cb v y bv hy)))
  intro x y hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact link_mono G.Adj (fun _ => Or.inl) (ca x y hx hy)
  · exact cross x y hx hy
  · exact reach_symm G.Adj sym (cross y x hy hx)
  · exact link_mono G.Adj (fun _ => Or.inr) (cb x y hx hy)

theorem boundary_step (h : G.Preconnected) {P : V → Prop} {u v : V}
    (hu : P u) (hv : ¬ P v) : ∃ a b, P a ∧ ¬ P b ∧ G.Adj a b := by
  obtain ⟨p⟩ := h u v
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c e p ih =>
    by_cases H : P b
    · exact ih H hv
    · exact ⟨a,b,hu,H,e⟩

theorem extract (T : G.IsTree) (rc : ∀ i, Conn G.Adj (R i))
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) (t : ℝ) (ht : 0 < t)
    (cover : ∀ v, atCell R z v = t) :
    ∃ P : Finset I, Partition R P ∧ ∀ i ∈ P, 0 < z i := by
  classical
  let valid (P : Finset I) : Prop :=
    (∃ v, Covers R P v) ∧ Conn G.Adj (Covers R P) ∧ Separate R P ∧ ∀ i ∈ P, 0 < z i
  let pool := Finset.univ.filter valid
  let size (P : Finset I) := (Finset.univ.filter (Covers R P)).card
  have nonempty : pool.Nonempty := by
    let v := Classical.choice T.isConnected.nonempty
    have A : 0 < atCell R z v := by rwa [cover]
    have posi : ∃ i, 0 < z i ∧ R i v := by
      by_contra! h
      apply (not_le_of_gt A)
      apply Finset.sum_nonpos
      intro i _
      by_cases H : R i v
      · rw [if_pos H]; exact le_of_not_gt (fun K => h i K H)
      · simp [H]
    obtain ⟨i,hi',H⟩ := posi
    refine ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_,?_⟩⟩
    · exact ⟨v,i,by simp,H⟩
    · have eq : Covers R {i} = R i := by
        funext x; apply propext
        constructor
        · rintro ⟨j,hj,Hj⟩; simpa using (Finset.mem_singleton.mp hj ▸ Hj)
        · exact fun H => ⟨i,by simp,H⟩
      rw [eq]; exact rc i
    · simp [Separate]
    · simpa using hi'
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image pool size nonempty
  obtain ⟨⟨root,hr⟩,conn,sep,pos⟩ := (Finset.mem_filter.mp hP).2
  refine ⟨P,⟨sep,?_⟩,pos⟩
  intro v
  apply Classical.byContradiction
  intro hv
  obtain ⟨a,b,ha,hb,ab⟩ := boundary_step G T.isConnected.preconnected hr hv
  obtain ⟨j,jP,ja⟩ := ha
  have jb : ¬R j b := fun jB => hb ⟨j,jP,jB⟩
  obtain ⟨i,hi,ib,ia⟩ := crossing R z hz ((cover a).trans (cover b).symm) j (pos j jP) ja jb
  have ha' : Covers R P a := ⟨j,jP,ja⟩
  have no := disjoint_across G T.IsAcyclic ab conn (rc i) ha' hb ia ib
  have iP : i ∉ P := fun e => hb ⟨i,e,ib⟩
  let Q := insert i P
  have cQ (v : V) : Covers R Q v ↔ Covers R P v ∨ R i v := by
    simp only [Covers,Q,Finset.mem_insert]
    aesop
  have good : Q ∈ pool := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨root,(cQ _).mpr (.inl hr)⟩,?_,?_,?_⟩
    · rw [funext fun x => propext (cQ x)]; exact conn_union G G.symm conn (rc i) ha' ib ab
    · intro r hr' s hs' w rw sw
      rcases Finset.mem_insert.mp hr' with er|hrr
      · rcases Finset.mem_insert.mp hs' with es|hss
        · exact er.trans es.symm
        · exact (no w ⟨s,hss,sw⟩ (er ▸ rw)).elim
      · rcases Finset.mem_insert.mp hs' with es|hss
        · exact (no w ⟨r,hrr,rw⟩ (es ▸ sw)).elim
        · exact sep r hrr s hss w rw sw
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hi
      · exact pos _ hk
  have strict : Finset.univ.filter (Covers R P) ⊂ Finset.univ.filter (Covers R Q) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cQ x).mpr (.inl (Finset.mem_filter.mp hx).2)⟩,?_⟩
    intro eq
    exact hb (Finset.mem_filter.mp (eq.symm ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ b,(cQ b).mpr (.inr ib)⟩ :
      b ∈ Finset.univ.filter (Covers R Q)) : b ∈ Finset.univ.filter (Covers R P))).2
  exact (not_lt_of_ge (hmax _ good)) (Finset.card_lt_card strict)

end TIR3.TreePartitionExtract
#print axioms TIR3.TreePartitionExtract.extract
