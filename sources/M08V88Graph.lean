import M07V80OrderReach

namespace TIR2.V88.Separators

variable {V : Type*}

variable (adj : V → V → Prop)
local notation "Reach" => Relation.ReflTransGen

/-- Connectivity after deleting all vertices outside a predicate. -/
def Link (P : V → Prop) (x y : V) : Prop := P x ∧ P y ∧ adj x y

def Conn (P : V → Prop) : Prop :=
  ∀ x y, P x → P y → Reach (Link adj P) x y

def DeleteTwo (u v : V) (x : V) : Prop := x ≠ u ∧ x ≠ v

/-- Local cubicity written as a list of exactly three distinct neighbours. -/
def Cubic : Prop := ∀ u, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  ∀ v, adj u v ↔ v = a ∨ v = b ∨ v = c

def Biconn : Prop := ∀ u, Conn adj (fun x => x ≠ u)

def SplitEdge (u v : V) : Prop := adj u v ∧ ¬ Conn adj (DeleteTwo u v)

theorem link_mono {P Q : V → Prop} (h : ∀ x, P x → Q x) {x y}
    (p : Reach (Link adj P) x y) : Reach (Link adj Q) x y := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail ⟨h _ hxy.1, h _ hxy.2.1,hxy.2.2⟩

theorem reach_closed {P Q : V → Prop} {x y} (p : Reach (Link adj P) x y)
    (hx : Q x) (h : ∀ a b, Link adj P a b → Q a → Q b) : Q y := by
  induction p with
  | refl => exact hx
  | tail _ hab ih => exact h _ _ hab ih

theorem reach_symm (sym : Symmetric adj) {P : V → Prop} {x y}
    (p : Reach (Link adj P) x y) : Reach (Link adj P) y x := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact (Relation.ReflTransGen.single ⟨hab.2.1,hab.1,sym hab.2.2⟩).trans ih

/-- A proper disconnected exterior component must contact both endpoints. -/
theorem contacts (sym : Symmetric adj) (bc : Biconn adj) {u v x y : V}
    (hx : DeleteTwo u v x) (hy : DeleteTwo u v y)
    (hxy : ¬ Reach (Link adj (DeleteTwo u v)) x y) :
    (∃ z, DeleteTwo u v z ∧ Reach (Link adj (DeleteTwo u v)) x z ∧ adj u z) ∧
    (∃ z, DeleteTwo u v z ∧ Reach (Link adj (DeleteTwo u v)) x z ∧ adj v z) := by
  classical
  have one {s t : V} (hsx : DeleteTwo s t x) (hsy : DeleteTwo s t y)
      (hsxy : ¬ Reach (Link adj (DeleteTwo s t)) x y) :
      ∃ z, DeleteTwo s t z ∧ Reach (Link adj (DeleteTwo s t)) x z ∧ adj s z := by
    by_contra hn
    let P : V → Prop := fun z => DeleteTwo s t z ∧ Reach (Link adj (DeleteTwo s t)) x z
    have start : P x := ⟨hsx,Relation.ReflTransGen.refl⟩
    have finish : P y := reach_closed adj (bc t x y hsx.2 hsy.2) start (by
      intro a b hab ha
      have hb : b ≠ s := by
        intro he
        subst b
        exact hn ⟨a,ha.1,ha.2,sym hab.2.2⟩
      exact ⟨⟨hb,hab.2.1⟩,ha.2.tail ⟨ha.1,⟨hb,hab.2.1⟩,hab.2.2⟩⟩)
    exact hsxy finish.2
  refine ⟨one hx hy hxy,?_⟩
  have hsym : ∀ z, DeleteTwo v u z → DeleteTwo u v z := fun _ h => ⟨h.2,h.1⟩
  obtain ⟨z,hz,hxz,hvz⟩ := one (s := v) (t := u) ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩
    (fun p => hxy (link_mono adj hsym p))
  exact ⟨z,hsym z hz,link_mono adj hsym hxz,hvz⟩

/-- Exactly two components remain.  Each endpoint has one neighbour in each. -/
theorem split_structure (sym : Symmetric adj) (cub : Cubic adj) (bc : Biconn adj)
    {u v : V} (h : SplitEdge adj u v) :
    ∃ a b c d,
      DeleteTwo u v a ∧ DeleteTwo u v b ∧ DeleteTwo u v c ∧ DeleteTwo u v d ∧
      (∀ w, adj u w ↔ w = v ∨ w = a ∨ w = b) ∧
      (∀ w, adj v w ↔ w = u ∨ w = c ∨ w = d) ∧
      Reach (Link adj (DeleteTwo u v)) a c ∧
      Reach (Link adj (DeleteTwo u v)) b d ∧
      ¬ Reach (Link adj (DeleteTwo u v)) a b ∧
      ∀ w, DeleteTwo u v w →
        Reach (Link adj (DeleteTwo u v)) a w ∨ Reach (Link adj (DeleteTwo u v)) b w := by
  classical
  have hd : ∃ x y, DeleteTwo u v x ∧ DeleteTwo u v y ∧ ¬ Reach (Link adj (DeleteTwo u v)) x y := by
    have hh := h.2
    unfold Conn at hh
    push_neg at hh
    exact hh
  obtain ⟨x,y,hx,hy,hxy⟩ := hd
  have hyx : ¬ Reach (Link adj (DeleteTwo u v)) y x := fun p => hxy (reach_symm adj sym p)
  obtain ⟨⟨a,ha,hxa,hua⟩,⟨c,hc,hxc,hvc⟩⟩ := contacts adj sym bc hx hy hxy
  obtain ⟨⟨b,hb,hyb,hub⟩,⟨d,hd,hyd,hvd⟩⟩ := contacts adj sym bc hy hx hyx
  have noab : ¬ Reach (Link adj (DeleteTwo u v)) a b :=
    fun p => hxy (hxa.trans (p.trans (reach_symm adj sym hyb)))
  have nocd : ¬ Reach (Link adj (DeleteTwo u v)) c d :=
    fun p => hxy (hxc.trans (p.trans (reach_symm adj sym hyd)))
  have three (q i j k : V) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (hi : adj q i) (hj : adj q j) (hk : adj q k) :
      ∀ w, adj q w ↔ w = i ∨ w = j ∨ w = k := by
    obtain ⟨p,r,s,hpr,hps,hrs,he⟩ := cub q
    have incl : ({i,j,k} : Finset V) ⊆ {p,r,s} := by
      intro z hz
      have hz' : z = i ∨ z = j ∨ z = k := by simpa using hz
      have hz'' : adj q z := by rcases hz' with rfl|rfl|rfl <;> assumption
      simpa using (he z).mp hz''
    have eql : ({i,j,k} : Finset V) = {p,r,s} := by
      apply Finset.eq_of_subset_of_card_le incl
      simp [ij,ik,jk,hpr,hps,hrs]
    intro w
    have H₁ : w ∈ ({i,j,k} : Finset V) ↔ w = i ∨ w = j ∨ w = k := by simp
    rw [← H₁, eql,he]
    simp
  have ua : ∀ w, adj u w ↔ w = v ∨ w = a ∨ w = b :=
    three u v a b ha.2.symm hb.2.symm (fun p => noab (p ▸ Relation.ReflTransGen.refl)) h.1 hua hub
  have vc : ∀ w, adj v w ↔ w = u ∨ w = c ∨ w = d :=
    three v u c d hc.1.symm hd.1.symm (fun p => nocd (p ▸ Relation.ReflTransGen.refl)) (sym h.1) hvc hvd
  refine ⟨a,b,c,d,ha,hb,hc,hd,ua,vc,(reach_symm adj sym hxa).trans hxc,
    (reach_symm adj sym hyb).trans hyd,noab,?_⟩
  intro w hw
  by_contra! hno
  obtain ⟨⟨z,hz,hwz,huz⟩,_⟩ := contacts adj sym bc hw ha
    (fun p => hno.1 (reach_symm adj sym p))
  rcases (ua z).mp huz with rfl|rfl|rfl
  · exact hz.2 rfl
  · exact hno.1 (reach_symm adj sym hwz)
  · exact hno.2 (reach_symm adj sym hwz)

theorem split_edge_matching (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {u v w : V}
    (uv : SplitEdge adj u v) (uw : SplitEdge adj u w) : v = w := by
  classical
  by_contra hne
  obtain ⟨a,b,c,d,ha,hb,hc,hd,U,Vs,ac,bd,nab,cover⟩ :=
    split_structure adj sym cub bc uv
  obtain ⟨i,j,k,l,hi,hj,hk,hl,U',W,ik,jl,nij,cover'⟩ :=
    split_structure adj sym cub bc uw
  have prove (p q r : V) (hp : DeleteTwo u v p) (hq : DeleteTwo u v q)
      (hr : DeleteTwo u v r) (pq : ¬ Reach (Link adj (DeleteTwo u v)) p q)
      (qr : Reach (Link adj (DeleteTwo u v)) q r) (vr : adj v r)
      (U : ∀ x, adj u x ↔ x = v ∨ x = p ∨ x = q) (hwp : w = p) : False := by
    have qv : Reach (Link adj (DeleteTwo u w)) q v := by
      have qnw : q ≠ w := fun h => pq (by rw [← hwp, h])
      have invariant :
          ∀ z, z ≠ w ∧ Reach (Link adj (DeleteTwo u v)) q z →
            ∀ z', Link adj (DeleteTwo u v) z z' →
            DeleteTwo u w z' := by
        intro z hz z' hzz'
        refine ⟨hzz'.2.1.1,?_⟩
        intro he
        exact pq (reach_symm adj sym (by rw [← hwp, ← he]; exact hz.2.tail hzz'))
      have lifts (z : V) (hreach : Reach (Link adj (DeleteTwo u v)) q z) :
          z ≠ w ∧ Reach (Link adj (DeleteTwo u w)) q z := by
        induction hreach with
        | refl => exact ⟨qnw,Relation.ReflTransGen.refl⟩
        | tail hp' hstep ih =>
          have he := invariant _ ⟨ih.1,hp'⟩ _ hstep
          exact ⟨he.2,ih.2.tail ⟨⟨hstep.1.1,ih.1⟩,he,hstep.2.2⟩⟩
      obtain ⟨hrw,hqr⟩ := lifts r qr
      exact hqr.tail ⟨⟨hr.1,hrw⟩,⟨fun h => irrefl u (h ▸ uv.1),hne⟩,sym vr⟩
    have hvU := (U' v).mp uv.1
    have hqU := (U' q).mp ((U q).mpr (Or.inr (Or.inr rfl)))
    have qnw : q ≠ w := fun h => pq (by rw [← hwp, h])
    rcases hvU with hh|rfl|rfl
    · exact hne hh
    · rcases hqU with hh|hh|rfl
      · exact qnw hh
      · exact hq.2 hh
      · exact nij (reach_symm adj sym qv)
    · rcases hqU with hh|rfl|hh
      · exact qnw hh
      · exact nij qv
      · exact hq.2 hh
  rcases (U w).mp uw.1 with h|h|h
  · exact hne h.symm
  · exact prove a b d ha hb hd nab bd ((Vs d).mpr (Or.inr (Or.inr rfl))) U h
  · exact prove b a c hb ha hc (fun p => nab (reach_symm adj sym p)) ac
      ((Vs c).mpr (Or.inr (Or.inl rfl))) (fun x => by rw [U]; tauto) h

#print axioms split_structure
#print axioms split_edge_matching
end TIR2.V88.Separators
