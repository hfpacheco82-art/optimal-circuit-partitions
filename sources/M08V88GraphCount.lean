import M08V88GraphOpen

namespace TIR2.V88.Separators

variable {V I : Type*}
local notation "Reach" => Relation.ReflTransGen
variable {adj : V → V → Prop} {M : SplitSpec (I := I) adj} (L : SideLabels M)

theorem mixed_preserves_bit {A : V → V → Prop} {P : I → Prop} {x y : Copy L}
    (h : Reach (mixed L A P) x y) (i : I) (hn : ¬ P i) : x.bits i = y.bits i := by
  induction h with
  | refl => rfl
  | tail _ he ih =>
    rcases he with he|⟨j,hP,haux⟩
    · exact ih.trans (congrFun he.1.2 i)
    · have hne : i ≠ j := fun e => hn (e.symm ▸ hP)
      exact ih.trans (aux_other_bits L hne haux)

theorem mixed_bit_change {A : V → V → Prop} {P : I → Prop} {x y : Copy L}
    (h : Reach (mixed L A P) x y) (i : I) (hne : x.bits i ≠ y.bits i) :
    ∃ p, Reach (mixed L A P) x p ∧ p.orig = M.left i := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail a b ht he ih =>
    by_cases h : x.bits i = a.bits i
    · rcases he with he|⟨j,hP,haux⟩
      · exact (hne (h.trans (congrFun he.1.2 i))).elim
      · by_cases eq : i = j
        · exact ⟨_,ht,eq.symm ▸ haux.1⟩
        · exact (hne (h.trans (aux_other_bits L eq haux))).elim
    · exact ih h

/-- Which side of each cut is visible when only a set of auxiliary edges
has been removed? All other coordinates are set to false. -/
def trim [DecidableEq I] (S : Finset I) (b : I → Bool) : I → Bool :=
  fun i => if i ∈ S then b i else false

theorem trim_mem [DecidableEq I] {S : Finset I} {b : I → Bool} {i : I} (h : i ∈ S) :
    trim S b i = b i := if_pos h

theorem trim_eq_iff [DecidableEq I] {S : Finset I} {b c : I → Bool} :
    trim S b = trim S c ↔ ∀ i ∈ S, b i = c i := by
  constructor
  · intro h i hi; simpa [trim,hi] using congrFun h i
  · intro h; funext i; by_cases hi : i ∈ S <;> simp [trim,hi,h i]

theorem trim_insert [DecidableEq I] (S : Finset I) (i : I) (b : I → Bool) :
    trim S (trim (insert i S) b) = trim S b := by
  apply trim_eq_iff.mpr
  intro j hj
  exact trim_mem (Finset.mem_insert_of_mem hj)

theorem trim_idem [DecidableEq I] (S : Finset I) (b : I → Bool) :
    trim S (trim S b) = trim S b :=
  trim_eq_iff.mpr fun _ hj => trim_mem hj

theorem enlarge_connected_of_open (sym : Symmetric adj) (irrefl : Irreflexive adj)
    (cub : Cubic adj) (bc : Biconn adj) {s t : V} (hs : adj s t)
    (hopen : ∀ i, ¬ Ends (M := M) s t i) (x y : Copy L) :
    Reach (enlarged L (Enabled s t)) x y := by
  have ha (i : I) : Enabled s t (M.left i) (M.right i) ∧ Enabled s t (M.right i) (M.left i) := by
    constructor
    · intro h
      exact hopen i (h.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.2.symm,h.1.symm⟩))
    · intro h
      exact hopen i (h.elim (fun h => .inr ⟨h.1.symm,h.2.symm⟩) (fun h => .inl ⟨h.2.symm,h.1.symm⟩))
  exact reach_lift L sym ha (base_open_connected sym irrefl cub bc hs x.orig y.orig) x y rfl rfl

theorem enlarge_closed_connected {A : V → V → Prop}
    (h : ∀ x y, Reach (enlarged L A) x y) (x y : Copy L) :
    Reach (enlarged L (fun _ _ => True)) x y := by
  have hh := h x y
  induction hh with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih =>
    apply ih.tail
    rcases he with he|he
    · exact .inl ⟨he.1,trivial⟩
    · exact .inr he

theorem bit_diff_forces_bridge_slice [DecidableEq I] {A : V → V → Prop}
    (hconn : ∀ x y, Reach (enlarged L A) x y) {S : Finset I} {i : I}
    {x y : Copy L} (hs : trim S x.bits = trim S y.bits)
    (hi : x.bits i ≠ y.bits i) :
    trim S x.bits = trim S (bridgeCopy L i (x.bits i)).bits := by
  obtain ⟨p,hp,ho⟩ := mixed_bit_change L
    (mixed_reach_of_mask L S (trim_eq_iff.mp hs) (hconn x y)) i hi
  have hxp : trim S x.bits = trim S p.bits :=
    trim_eq_iff.mpr fun j hj => mixed_preserves_bit L hp j (fun h => h hj)
  have he : i ∉ S := fun hiS => hi (trim_eq_iff.mp hs i hiS)
  rw [hxp, ← bridgeCopy_unique L i ho]
  apply trim_eq_iff.mpr
  intro j hj
  have hne : j ≠ i := fun eql => he (eql ▸ hj)
  simp [bridgeCopy,hne]

section Finite
variable [Fintype I] [Fintype V] [DecidableEq I]

noncomputable instance : Fintype (Copy L) := by
  classical
  exact Fintype.ofInjective (fun c : Copy L => (c.orig,c.bits))
    (fun x y h => Copy.ext' L (congrArg Prod.fst h) (congrArg Prod.snd h))

noncomputable def seen (S : Finset I) : Finset (I → Bool) := by
  classical
  exact Finset.univ.image (fun (x : Copy L) => trim S x.bits)

theorem seen_mem {S : Finset I} {b : I → Bool} :
    b ∈ seen L S ↔ ∃ x : Copy L, trim S x.bits = b := by
  classical
  simp [seen]

theorem seen_empty [Nonempty V] : (seen L ∅).card = 1 := by
  classical
  have ht : seen L ∅ = {fun _ => false} := by
    ext b
    simp [seen_mem,trim]
    constructor
    · rintro ⟨_,h⟩; exact h.symm
    · intro h
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨defaultCopy L v,h.symm⟩
  simp [ht]

/-- Adding the ith cut splits exactly one previous component, the one
containing the two endpoints of the ith auxiliary bridge. -/
theorem seen_insert {A : V → V → Prop} (hconn : ∀ x y, Reach (enlarged L A) x y)
    (S : Finset I) (i : I) (hi : i ∉ S) :
    (seen L (insert i S)).card = (seen L S).card + 1 := by
  classical
  let sf := bridgeCopy L i false
  let st := bridgeCopy L i true
  let b₀ := trim (insert i S) sf.bits
  let b₁ := trim (insert i S) st.bits
  have hbs : b₀ i = false ∧ b₁ i = true := by
    constructor <;> simp [b₀,b₁,sf,st,trim_mem (Finset.mem_insert_self _ _)]
  have heq : trim S b₀ = trim S b₁ := by
    dsimp [b₀,b₁,sf,st]
    rw [trim_insert,trim_insert]
    apply trim_eq_iff.mpr
    intro j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    simp [bridgeCopy,ne]
  have b01 : b₀ ≠ b₁ := fun he => by simpa [hbs.1,hbs.2] using congrFun he i
  have hmem : b₁ ∈ seen L (insert i S) := seen_mem L |>.mpr ⟨st,rfl⟩
  let F := (seen L (insert i S)).erase b₁
  have inject : Set.InjOn (trim S) (↑F : Set (I → Bool)) := by
    intro p hp q hq h
    obtain ⟨x,hx⟩ := (seen_mem L).mp (Finset.mem_erase.mp hp).2
    obtain ⟨y,hy⟩ := (seen_mem L).mp (Finset.mem_erase.mp hq).2
    have hs : trim S x.bits = trim S y.bits := by simpa [← hx,← hy,trim_insert] using h
    by_cases hi' : x.bits i = y.bits i
    · rw [← hx,← hy]
      exact trim_eq_iff.mpr fun j hj => (Finset.mem_insert.mp hj).elim
        (fun a => a.symm ▸ hi') (trim_eq_iff.mp hs j)
    · have pq1 : p = b₁ ∨ q = b₁ := by
        have mx : trim S x.bits = trim S (bridgeCopy L i (x.bits i)).bits :=
          bit_diff_forces_bridge_slice L hconn hs hi'
        have my : trim S y.bits = trim S (bridgeCopy L i (y.bits i)).bits :=
          bit_diff_forces_bridge_slice L hconn hs.symm (Ne.symm hi')
        have pos {c : Copy L} {r : I → Bool} (hr : trim (insert i S) c.bits = r)
            (hm : trim S c.bits = trim S (bridgeCopy L i (c.bits i)).bits)
            (hb : c.bits i = true) : r = b₁ := by
          rw [hb] at hm
          rw [← hr]
          apply trim_eq_iff.mpr
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl|hs
          · simpa [st] using hb
          · exact trim_eq_iff.mp hm j hs
        cases hx' : x.bits i
        · have hy' : y.bits i = true := by cases h' : y.bits i <;> simp_all
          exact .inr (pos hy my hy')
        · exact .inl (pos hx mx hx')
      exact (pq1.elim (Finset.mem_erase.mp hp).1 (Finset.mem_erase.mp hq).1).elim
  have image : F.image (trim S) = seen L S := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x,rfl⟩ := (seen_mem L).mp (Finset.mem_erase.mp hq).2
      rw [trim_insert]
      exact (seen_mem L).mpr ⟨x,rfl⟩
    · intro hp
      obtain ⟨x,rfl⟩ := (seen_mem L).mp hp
      let q := trim (insert i S) x.bits
      by_cases hq : q = b₁
      · refine Finset.mem_image.mpr ⟨b₀,Finset.mem_erase.mpr
          ⟨b01,(seen_mem L).mpr ⟨sf,rfl⟩⟩,?_⟩
        rw [heq, ← hq]
        exact trim_insert S i x.bits
      · exact Finset.mem_image.mpr ⟨q,Finset.mem_erase.mpr
          ⟨hq,(seen_mem L).mpr ⟨x,rfl⟩⟩,trim_insert S i x.bits⟩
  have card : (seen L S).card = F.card := by
    rw [← image]
    exact Finset.card_image_of_injOn inject
  rw [card,Finset.card_erase_of_mem hmem]
  have p := Finset.card_pos.mpr ⟨b₁,hmem⟩
  omega

theorem seen_card [Nonempty V] {A : V → V → Prop} (hconn : ∀ x y, Reach (enlarged L A) x y)
    (S : Finset I) : (seen L S).card = S.card + 1 := by
  induction S using Finset.induction_on with
  | empty => simpa using seen_empty L
  | @insert i S hi ih =>
    rw [seen_insert L hconn S i hi,ih,Finset.card_insert_of_not_mem hi]

/-- The simultaneous split yields exactly |M|+1 components, represented
without taking an implementation-dependent quotient. -/
theorem component_count [Nonempty V] {A : V → V → Prop}
    (hconn : ∀ x y, Reach (enlarged L A) x y) :
    (Finset.univ.image (fun c : Copy L => c.bits)).card = Fintype.card I + 1 := by
  classical
  have hh (c : Copy L) : trim Finset.univ c.bits = c.bits := by funext j; simp [trim]
  simpa only [seen,hh,Finset.card_univ] using (seen_card L hconn Finset.univ)


/-- The quotient on actual bit vectors, with one labelled link per
auxiliary edge.  Distinct auxiliary indices change distinct coordinates. -/
def quotientAdj (i : I) (b c : I → Bool) : Prop :=
  ∃ x y : Copy L, x.bits = b ∧ y.bits = c ∧ aux L i x y

theorem quotient_connected {A : V → V → Prop} {x y : Copy L}
    (h : Reach (enlarged L A) x y) :
    Reach (fun b c => ∃ i, quotientAdj L i b c) x.bits y.bits := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih =>
    rcases he with he|⟨i,hi⟩
    · exact he.1.2 ▸ ih
    · exact ih.tail ⟨i,_,_,rfl,rfl,hi⟩

theorem quotient_edge_bridge {i : I} {b c : I → Bool} (h : quotientAdj L i b c) :
    ¬ Reach (fun p q => ∃ j, j ≠ i ∧ quotientAdj L j p q) b c := by
  intro hc
  obtain ⟨x,y,rfl,rfl,hxy⟩ := h
  apply hxy.2.2
  clear hxy
  change _ = _ 
  generalize he : y.bits = z at hc ⊢
  clear he y
  induction hc with
  | refl => rfl
  | tail _ hh ih =>
    obtain ⟨j,hne,p,q,rfl,rfl,hpq⟩ := hh
    exact ih.trans (aux_other_bits L (Ne.symm hne) hpq)

theorem quotient_one_edge_per_index (i : I) :
    quotientAdj L i (bridgeCopy L i false).bits (bridgeCopy L i true).bits ∧
    ∀ b c, quotientAdj L i b c →
      (b = (bridgeCopy L i false).bits ∧ c = (bridgeCopy L i true).bits) ∨
      (b = (bridgeCopy L i true).bits ∧ c = (bridgeCopy L i false).bits) := by
  constructor
  · exact ⟨_,_,rfl,rfl,rfl,rfl,by simp⟩
  · rintro b c ⟨x,y,rfl,rfl,hx,hy,hneq⟩
    rw [← bridgeCopy_unique L i hx,← bridgeCopy_unique L i hy]
    cases h₁ : x.bits i <;> cases h₂ : y.bits i <;> simp_all
end Finite
#print axioms component_count
#print axioms quotient_connected
#print axioms quotient_edge_bridge
#print axioms quotient_one_edge_per_index
#print axioms enlarge_connected_of_open
end TIR2.V88.Separators
