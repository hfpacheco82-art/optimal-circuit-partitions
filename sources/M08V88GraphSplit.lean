import M08V88Graph

namespace TIR2.V88.Separators

variable {V I : Type*}
local notation "Reach" => Relation.ReflTransGen

/-- Labelled selected edges; equal selected edges are indexed only once. -/
structure SplitSpec (adj : V → V → Prop) where
  left : I → V
  right : I → V
  distinct : ∀ i, left i ≠ right i
  edge : ∀ i, SplitEdge adj (left i) (right i)
  disjoint : ∀ i j x, (x = left i ∨ x = right i) → (x = left j ∨ x = right j) → i = j

variable {adj : V → V → Prop} (M : SplitSpec (I := I) adj)

def Endpoint (i : I) (x : V) : Prop := x = M.left i ∨ x = M.right i

/-- Component-side labels on the vertices of each selected edge's exterior.
Labels at the endpoints themselves have no meaning until lifting the vertex. -/
structure SideLabels where
  side : I → V → Bool
  same : ∀ i x y, ¬ Endpoint M i x → ¬ Endpoint M i y →
    adj x y → side i x = side i y
  /-- The two neighbours other than the opposite endpoint occupy the two sides. -/
  port : ∀ i x, Endpoint M i x → ∀ t : Bool,
    ∃! y, ¬ Endpoint M i y ∧ adj x y ∧ side i y = t

noncomputable def labels (sym : Symmetric adj) (cub : Cubic adj)
    (bc : Biconn adj) : SideLabels M := by
  classical
  have data i := split_structure adj sym cub bc (M.edge i)
  choose a b c d ha hb hc hd UA VC AC BD NAB Cov using data
  let const := fun (i : I) (x : V) =>
    decide (Reach (Link adj (DeleteTwo (M.left i) (M.right i))) (a i) x)
  have notA (i : I) (x : V)
      (hx : Reach (Link adj (DeleteTwo (M.left i) (M.right i))) (b i) x) :
      const i x = false := by
    exact decide_eq_false (fun p => NAB i (p.trans (reach_symm adj sym hx)))
  have bit_a (i : I) : const i (a i) = true := decide_eq_true Relation.ReflTransGen.refl
  have bit_b (i : I) : const i (b i) = false := notA i _ Relation.ReflTransGen.refl
  have bit_c (i : I) : const i (c i) = true := decide_eq_true (AC i)
  have bit_d (i : I) : const i (d i) = false := notA i _ (BD i)
  refine ⟨const,?_ ,?_⟩
  · intro i x y hx hy hxy
    have Hx : DeleteTwo (M.left i) (M.right i) x := ⟨fun h => hx (.inl h),fun h => hx (.inr h)⟩
    have Hy : DeleteTwo (M.left i) (M.right i) y := ⟨fun h => hy (.inl h),fun h => hy (.inr h)⟩
    dsimp [const]
    congr 1
    apply propext
    exact ⟨fun h => h.tail ⟨Hx,Hy,hxy⟩,fun h => h.tail ⟨Hy,Hx,sym hxy⟩⟩
  · have neEP (i : I) (x : V) (h : DeleteTwo (M.left i) (M.right i) x) :
        ¬ Endpoint M i x := fun e => e.elim h.1 h.2
    intro i x hx t
    rcases hx with rfl|rfl
    · cases t
      · refine ⟨b i,⟨neEP i _ (hb i),(UA i _).mpr (Or.inr (Or.inr rfl)),bit_b i⟩,?_⟩
        rintro y ⟨hy,had,hb'⟩
        rcases (UA i _).mp had with h|rfl|rfl
        · exact (hy (.inr h)).elim
        · rw [bit_a] at hb'; contradiction
        · rfl
      · refine ⟨a i,⟨neEP i _ (ha i),(UA i _).mpr (Or.inr (Or.inl rfl)),bit_a i⟩,?_⟩
        rintro y ⟨hy,had,hb'⟩
        rcases (UA i _).mp had with h|rfl|rfl
        · exact (hy (.inr h)).elim
        · rfl
        · rw [bit_b] at hb'; contradiction
    · cases t
      · refine ⟨d i,⟨neEP i _ (hd i),(VC i _).mpr (Or.inr (Or.inr rfl)),bit_d i⟩,?_⟩
        rintro y ⟨hy,had,hb'⟩
        rcases (VC i _).mp had with h|rfl|rfl
        · exact (hy (.inl h)).elim
        · rw [bit_c] at hb'; contradiction
        · rfl
      · refine ⟨c i,⟨neEP i _ (hc i),(VC i _).mpr (Or.inr (Or.inl rfl)),bit_c i⟩,?_⟩
        rintro y ⟨hy,had,hb'⟩
        rcases (VC i _).mp had with h|rfl|rfl
        · exact (hy (.inl h)).elim
        · rfl
        · rw [bit_d] at hb'; contradiction

variable {M} (L : SideLabels M)

structure Copy where
  orig : V
  bits : I → Bool
  fixed : ∀ i, ¬ Endpoint M i orig → bits i = L.side i orig

@[ext] theorem Copy.ext' {x y : Copy L} (h : x.orig = y.orig)
    (g : x.bits = y.bits) : x = y := by cases x; cases y; cases h; cases g; rfl

/-- The simple split graph: copies of an original edge must have equal side vectors. -/
def core (x y : Copy L) : Prop := adj x.orig y.orig ∧ x.bits = y.bits

def Ends (x y : V) (i : I) : Prop :=
  (x = M.left i ∧ y = M.right i) ∨ (x = M.right i ∧ y = M.left i)

def Enabled (s t x y : V) : Prop := ¬ ((x = s ∧ y = t) ∨ (x = t ∧ y = s))

def boundedCore (A : V → V → Prop) (x y : Copy L) : Prop :=
  core L x y ∧ A x.orig y.orig

def aux (i : I) (x y : Copy L) : Prop :=
  x.orig = M.left i ∧ y.orig = M.left i ∧ x.bits i ≠ y.bits i

def enlarged (A : V → V → Prop) (x y : Copy L) : Prop :=
  boundedCore L A x y ∨ ∃ i, aux L i x y

theorem aux_other_bits {i j : I} (ne : j ≠ i) {x y : Copy L}
    (h : aux L i x y) : x.bits j = y.bits j := by
  have hx : ¬ Endpoint M j x.orig := fun h' => ne (M.disjoint j i x.orig h' (.inl h.1))
  have hy : ¬ Endpoint M j y.orig := fun h' => ne (M.disjoint j i y.orig h' (.inl h.2.1))
  rw [x.fixed j hx,y.fixed j hy,h.1,h.2.1]

def copyAt (x : V) (bits : I → Bool)
    (fixed : ∀ i, ¬ Endpoint M i x → bits i = L.side i x) : Copy L := ⟨x,bits,fixed⟩

def defaultCopy (x : V) : Copy L := copyAt L x (fun i => L.side i x) (fun _ _ => rfl)

theorem liftedEdge (sym : Symmetric adj) {u v : V} (huv : adj u v) :
    ∃ x y : Copy L, x.orig = u ∧ y.orig = v ∧ core L x y := by
  classical
  let k := fun i => if Endpoint M i u then L.side i v else L.side i u
  let x := copyAt L u k (by intro i h; simp [k,h])
  let y := copyAt L v k (by
    intro i hy
    by_cases hx : Endpoint M i u
    · simp [k,hx]
    · simpa [k,hx] using L.same i u v hx hy huv)
  exact ⟨x,y,rfl,rfl,huv,rfl⟩

theorem connectedFibre (sym : Symmetric adj) {A : V → V → Prop}
    (ha : ∀ i, A (M.left i) (M.right i) ∧ A (M.right i) (M.left i))
    {x y : Copy L} (hv : x.orig = y.orig) :
    Reach (enlarged L A) x y := by
  classical
  by_cases hb : x.bits = y.bits
  · have hh := Copy.ext' L hv hb
    subst y; exact Relation.ReflTransGen.refl
  have hh : ∃ i, x.bits i ≠ y.bits i := by
    simpa [funext_iff] using hb
  obtain ⟨i,hi⟩ := hh
  have hx : Endpoint M i x.orig := by
    by_contra hn
    have hn' : ¬ Endpoint M i y.orig := hv ▸ hn
    exact hi (by rw [x.fixed i hn,y.fixed i hn',hv])
  rcases hx with hl|hr
  · exact Relation.ReflTransGen.single (.inr ⟨i,hl,hv ▸ hl,hi⟩)
  · let xx := copyAt L (M.left i) x.bits (by
      intro j hj
      have ne : j ≠ i := fun e => hj (.inl (congrArg M.left e.symm))
      have hxj : ¬ Endpoint M j x.orig := fun hj' => ne (M.disjoint j i x.orig hj' (.inr hr))
      have had := L.same j x.orig (M.left i) hxj hj (hr ▸ sym (M.edge i).1)
      exact (x.fixed j hxj).trans had)
    let yy := copyAt L (M.left i) y.bits (by
      intro j hj
      have ne : j ≠ i := fun e => hj (.inl (congrArg M.left e.symm))
      have hr' : y.orig = M.right i := hv ▸ hr
      have hyj : ¬ Endpoint M j y.orig := fun hj' => ne (M.disjoint j i y.orig hj' (.inr hr'))
      have had := L.same j (M.left i) y.orig hj hyj (hr' ▸ (M.edge i).1)
      exact (y.fixed j hyj).trans had.symm)
    have h₁ : enlarged L A x xx := .inl ⟨⟨hr ▸ sym (M.edge i).1,rfl⟩, hr ▸ (ha i).2⟩
    have h₂ : enlarged L A xx yy := .inr ⟨i,rfl,rfl,hi⟩
    have h₃ : enlarged L A yy y :=
      .inl ⟨⟨(hv ▸ hr : y.orig = M.right i) ▸ (M.edge i).1,rfl⟩,
        (hv ▸ hr : y.orig = M.right i) ▸ (ha i).1⟩
    exact ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃

theorem reach_lift (sym : Symmetric adj) {A : V → V → Prop}
    (ha : ∀ i, A (M.left i) (M.right i) ∧ A (M.right i) (M.left i))
    {u v : V} (huv : Reach (fun a b => adj a b ∧ A a b) u v) :
    ∀ x y : Copy L, x.orig = u → y.orig = v → Reach (enlarged L A) x y := by
  induction huv with
  | refl => intro x y hx hy; exact connectedFibre L sym ha (hx.trans hy.symm)
  | @tail a b _ hab ih =>
    intro x y hx hy
    obtain ⟨pa,pb,hpa,hpb,pab⟩ := liftedEdge L sym hab.1
    have hp : enlarged L A pa pb := .inl ⟨pab,by rw [hpa,hpb]; exact hab.2⟩
    exact ((ih x pa hx hpa).tail hp).trans (connectedFibre L sym ha (hpb.trans hy.symm))

theorem reach_project {A : V → V → Prop} {x y : Copy L}
    (h : Reach (enlarged L A) x y) :
    Reach (fun a b => adj a b ∧ A a b) x.orig y.orig := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    rcases hxy with ⟨⟨had,_⟩,ha⟩|⟨i,hx,hy,_⟩
    · exact ih.tail ⟨had,ha⟩
    · rwa [hx,← hy] at ih

/-- Removing its own auxiliary edge leaves the two copies on opposite
sides of a genuine cut even if all other auxiliary edges are retained. -/
theorem aux_bridge {A : V → V → Prop} (i : I) {x y : Copy L}
    (hxy : aux L i x y) :
    ¬ Reach (fun p q => boundedCore L A p q ∨ ∃ j, j ≠ i ∧ aux L j p q) x y := by
  intro h
  apply hxy.2.2
  clear hxy
  induction h with
  | refl => rfl
  | tail _ h' ih =>
    rcases h' with ⟨⟨_,he⟩,_⟩|⟨j,hne,haux⟩
    · exact ih.trans (congrFun he i)
    · exact ih.trans (aux_other_bits L hne.symm haux)

#print axioms labels
#print axioms reach_lift
#print axioms reach_project
#print axioms aux_bridge
end TIR2.V88.Separators
