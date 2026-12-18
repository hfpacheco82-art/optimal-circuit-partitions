import M07V81TriangleFaceProjection
import M07V81TriangleTags
import M07V81TriangleLP

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M05.Core M05.V72 M06.Bridge
namespace TIR2.V81.Triangle
variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
variable {H : Network V E} (L : Labelling H)
abbrev TriKind (V E : Type*) := TrVertex V ⊕ (TrEdge V E ⊕ (V ⊕ Finset V))
def triTagKind : TriKind V E → Kind (TrVertex V) (TrEdge V E)
  | .inl u => .inl u
  | .inr (.inl e) => .inr (.inl e)
  | .inr (.inr (.inl v)) => .inr (.inr (triBlock v))
  | .inr (.inr (.inr S)) => .inr (.inr (liftSet L S))

theorem lifted_min_degree (S : Finset V) (hs : eligible H S) (u : TrVertex V)
    (hu : u ∈ liftSet L S) : 2 ≤ subdegree (Tr L) (inside (Tr L) (liftSet L S)) u := by
  obtain ⟨v,p⟩ := u
  obtain ⟨hv,hp⟩ := (mem_liftSet_iff L S v p).mp hu
  have hh := support_omission L v ({S} : Finset (Finset V)) (by simp [hs]) S (by simp [hv])
  simp only [decide_eq_true_eq] at hh
  obtain ⟨j,hpj,hj⟩ : ∃ j : Fin 3, p ≠ j ∧ L.port v j ∈ inside H S := by
    fin_cases p
    · rcases hh.2.2 with h|h
      · exact ⟨1,by decide,h⟩
      · exact ⟨2,by decide,h⟩
    · rcases hh.2.1 with h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨2,by decide,h⟩
    · rcases hh.1 with h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
  obtain ⟨k,hpk,hjk⟩ : ∃ k : Fin 3, p ≠ k ∧ j ≠ k := by
    fin_cases p <;> fin_cases j <;> (first | contradiction | exact of_decide_eq_true rfl)
  let e1 : TrEdge V E := Sum.inr (L.port v p)
  let e2 : TrEdge V E := Sum.inl (v,k)
  have he1 : e1 ∈ inside (Tr L) (liftSet L S) ∩ ports (Tr L) (v,p) :=
    Finset.mem_inter.mpr ⟨(ext_inside_lift_iff L S _).mpr hp,
      (mem_ports (Tr L) _ _).mpr ((in_trEnds_external L v p _).mpr rfl)⟩
  have he2I : e2 ∈ inside (Tr L) (liftSet L S) := by
    rw [mem_inside_iff_endpoints,internal_pair_ends L v p j k hpj hpk hjk,
      Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hu,(mem_liftSet_iff L S v j).mpr ⟨hv,hj⟩⟩
  have he2 : e2 ∈ inside (Tr L) (liftSet L S) ∩ ports (Tr L) (v,p) :=
    Finset.mem_inter.mpr ⟨he2I,(mem_ports (Tr L) _ _).mpr
      ((in_trEnds_internal L v v p k).mpr ⟨rfl,hpk⟩)⟩
  have H := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨he1,Finset.singleton_subset_iff.mpr he2⟩ :
    ({e1,e2} : Finset (TrEdge V E)) ⊆ inside (Tr L) (liftSet L S) ∩ ports (Tr L) (v,p))
  simpa [e1,e2,subdegree] using H

noncomputable def agg {I : Type*} [DecidableEq I] (tags : C → I) (z : C → ℝ) (i : I) : ℝ :=
  ∑ c, if tags c=i then z c else 0

theorem agg_read {I : Type*} [Fintype I] [DecidableEq I] (tags : C → I) (z : C → ℝ)
    (f : I → ℝ) : (∑ i, agg tags z i*f i) = ∑ c,z c*f (tags c) := by
  classical
  unfold agg
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (tags c)]
  · simp
  · intro j _ h; simp [h,eq_comm]
  · simp

theorem agg_nonneg {I : Type*} [DecidableEq I] (tags : C → I) (z : C → ℝ)
    (nn : ∀ c,0 ≤ z c) (i : I) : 0 ≤ agg tags z i := by
  unfold agg
  apply Finset.sum_nonneg
  intro c _
  split <;> simp [nn]

theorem agg_positive {I : Type*} [DecidableEq I] (tags : C → I) (z : C → ℝ)
    (i : I) (hi : 0 < agg tags z i) : ∃ c,0 < z c ∧ tags c=i := by
  by_contra hn
  have hh : ∀ c∈(Finset.univ : Finset C), (if tags c=i then z c else 0) ≤ 0 := by
    intro c _
    split
    · rename_i h
      exact le_of_not_gt (fun hp => hn ⟨c,hp,h⟩)
    · exact le_rfl
  exact (not_le_of_gt hi) (Finset.sum_nonpos hh)

theorem agg_of_positive {I : Type*} [DecidableEq I] (tags : C → I) (z : C → ℝ)
    (nn : ∀ c,0 ≤ z c) (c : C) (h : 0 < z c) : 0 < agg tags z (tags c) := by
  apply h.trans_le
  have ht := Finset.single_le_sum (f := fun b => if tags b = tags c then z b else 0)
     (fun b (_ : b ∈ Finset.univ) => by dsimp only; split <;> simp [nn]) (Finset.mem_univ c)
  simpa [agg] using ht

theorem lit_tagging (m : C → Patch V) (z : C → ℝ) (q : V → ℚ)
    (hq : ∀ v,0 ≤ q v ∧ q v ≤ 1/6) (hb : geomBudget H q)
    (hmin : ∀ c, minimal (trLabel L) (m c))
    (ht : ∀ c,0 < z c → trPrice q (m c) = 1) :
    ∃ tags : C → TriKind V E, ∀ c,0 < z c →
      m c = encodeMask (trLabel L) (triTagKind L (tags c)) ∧
      ∀ S, tags c = .inr (.inr (.inr S)) → eligible H S ∧ cost H (fun v => (q v:ℝ)) S = 6 := by
  classical
  have HH (c : C) : ∃ t : TriKind V E, 0 < z c →
      m c = encodeMask (trLabel L) (triTagKind L t) ∧
      ∀ S, t = .inr (.inr (.inr S)) → eligible H S ∧ cost H (fun v => (q v:ℝ)) S = 6 := by
    by_cases h : 0 < z c
    · rcases literal_tight_tags L _ (hmin c) q (fun v => (hq v).1) (fun v => (hq v).2) hb (ht c h)
        with ⟨u,hu⟩|⟨e,he⟩|⟨v,hv⟩|⟨S,hS,hn,hs⟩
      · exact ⟨.inl u,fun _ => ⟨hu,by simp⟩⟩
      · exact ⟨.inr (.inl e),fun _ => ⟨he,by simp⟩⟩
      · exact ⟨.inr (.inr (.inl v)),fun _ => ⟨hv,by simp⟩⟩
      · refine ⟨.inr (.inr (.inr S)),fun _ => ⟨hs,?_⟩⟩
        intro T hT
        obtain rfl : S=T := by simpa using hT
        have hcast : (((∑ v ∈ S,q v) + ((cut H S).card:ℚ)/6 : ℚ):ℝ) = ((1:ℚ):ℝ) :=
          congrArg (fun x : ℚ => (x:ℝ)) hn
        push_cast at hcast
        unfold cost
        exact ⟨hS,by linarith⟩
    · exact ⟨.inr (.inr (.inr ∅)),fun hp => (h hp).elim⟩
  choose t ht using HH
  exact ⟨t,ht⟩

#print axioms lifted_min_degree
#print axioms agg_read
#print axioms agg_nonneg
#print axioms agg_positive
#print axioms agg_of_positive
#print axioms lit_tagging


theorem literal_selector_optimal_support (m : C → Patch V) (z : C → ℝ)
    (q : V → ℚ) (hq : ∀ v,0 ≤ q v ∧ q v ≤ 1/6) (hunit : ∑ v,q v=1)
    (hbudget : geomBudget H q) (hu : eligible H Finset.univ)
    (hmin : ∀ c,minimal (trLabel L) (m c)) (hf : SelectorFeasible m z)
    (hopt : ∑ c,z c = 3 * Fintype.card V+1) :
    ∀ c,0 < z c → (∃ u,m c = singleTrio u) ∨ m c = (fun _ => starMask) := by
  classical
  letI : Nonempty V := Nonempty.intro hu.1.choose
  let K := trLabel L
  obtain ⟨hflag,htight⟩ :=
    (literal_selector_upper_and_tight L m z hf q hunit (fun v => (hq v).1) (fun v => (hq v).2)
      hbudget hmin).2 hopt
  obtain ⟨tags,htag⟩ := lit_tagging L m z q hq hbudget hmin htight
  let w := agg (triTagKind L ∘ tags) z
  let y (v : V) := agg tags z (.inr (.inr (.inl v)))
  let x (S : Finset V) := agg tags z (.inr (.inr (.inr S)))
  have read (g : Patch V → ℝ) :
      ∑ j : Kind (TrVertex V) (TrEdge V E), w j * g (encodeMask K j) = ∑ c,z c*g (m c) := by
    rw [agg_read]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : 0 < z c
    · exact congrArg (fun u => z c*g u) (htag c h).1.symm
    · have hzero := le_antisymm (le_of_not_gt h) (hf.1 c)
      simp [hzero]
  have hD (p : TrVertex V × Fin 4) :
      (∑ c, w c * (if p∈pointColumn (encodeMask K) c then 1 else 0)) = 1 := by
    simpa [pointColumn,bit] using (read (fun b => bit (selected (b p.1) p.2))).trans (hf.2.1 p)
  have hU (u : TrVertex V) (i : Fin 3) : flagMass (encodeMask K) w u i = 1 :=
    (read (fun b => ((flagAt (b u) i).toNat:ℝ))).trans (hflag u i)
  have x_nn S : 0 ≤ x S := agg_nonneg tags z hf.1 _
  have x_elig (S : Finset V) (hp : 0 < x S) :
      eligible H S ∧ cost H (fun v => (q v:ℝ)) S = 6 := by
    obtain ⟨c,hc,he⟩ := agg_positive tags z _ hp
    exact (htag c hc).2 S he
  have hwSupp (A : Finset (TrVertex V)) (hz : 0 < w (.inr (.inr A))) :
      ∀ u∈A,2 ≤ subdegree (Tr L) (inside (Tr L) A) u := by
    obtain ⟨c,hc,he⟩ := agg_positive (triTagKind L ∘ tags) z _ hz
    rcases hx : tags c with v | e | t
    · simp [Function.comp_def,hx,triTagKind] at he
    · simp [Function.comp_def,hx,triTagKind] at he
    · rcases t with v | S
      · simp only [Function.comp_def,hx,triTagKind,Sum.inr.injEq] at he
        exact he ▸ (triangle_block_eligible L v).2.2
      · simp only [Function.comp_def,hx,triTagKind,Sum.inr.injEq] at he
        exact he ▸ lifted_min_degree L S ((htag c hc).2 S hx).1
  obtain ⟨d,hd,hl,he,hcq,hcb⟩ :=
    unit_face_reads K w (tr_eligible L hu) (agg_nonneg _ _ hf.1) hD hwSupp hU
  have Htransport (f : Finset (TrVertex V) → ℝ) :
      (∑ A,w (.inr (.inr A)) * f A) =
        (∑ v,y v * f (triBlock v)) + ∑ S,x S * f (liftSet L S) := by
    let readIt (t : Kind (TrVertex V) (TrEdge V E)) : ℝ :=
      match t with | .inr (.inr A) => f A | _ => 0
    have H1 := agg_read (triTagKind L ∘ tags) z readIt
    have H2 := agg_read tags z (readIt ∘ triTagKind L)
    have H3 := H1.trans H2.symm
    simpa [Fintype.sum_sum_type,readIt,triTagKind,Function.comp_def,w,y,x] using H3
  obtain ⟨hy,hQ,hb⟩ := project_unit_face L (fun A => w (.inr (.inr A))) y x
    (fun S hz => (x_elig S (lt_of_le_of_ne (x_nn S) hz.symm)).1)
    Htransport d hcq hcb
  let F : Finset (Finset V) := Finset.univ.filter (fun S => S≠Finset.univ ∧ 0 < x S)
  have hF (S : Finset V) (hS : S ∈ F) : M06.V77.saturated H (fun v => (q v:ℝ)) S := by
    obtain ⟨_,hne,hp⟩ := Finset.mem_filter.mp hS
    have H := x_elig S hp
    exact ⟨H.1,hne,H.2⟩
  have outside (S : Finset V) (hn : S∉F) (hne : S≠Finset.univ) : x S = 0 := by
    exact le_antisymm (le_of_not_gt (fun hp => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,hp⟩))) (x_nn S)
  have sumSplit (f : Finset V → ℝ) :
      (∑ S,x S*f S) = x Finset.univ * f Finset.univ + ∑ S∈F,x S*f S := by
    have hh := Finset.sum_erase_add (f := fun S => x S*f S) (Finset.univ : Finset (Finset V))
      (Finset.mem_univ (Finset.univ : Finset V))
    have hg : (∑ S∈F,x S*f S) = ∑ S ∈ (Finset.univ : Finset (Finset V)).erase Finset.univ,x S*f S := by
      apply Finset.sum_subset
      · intro S hS
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1,Finset.mem_univ _⟩
      · intro S hS hn
        rw [outside S hn (Finset.mem_erase.mp hS).1,zero_mul]
    rw [hg,add_comm]
    exact hh.symm
  have hQC (v : V) : x Finset.univ + M06.V77.cover F x v = 1 := by
    have hh := sumSplit (fun S => if v∈S then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,Finset.mem_univ,if_true] at hh
    exact hh.symm.trans (hQ v)
  have hBC (v : V) (e : E) (he : e∈ports H v) : M06.V77.outgoing H F x v e = d := by
    have hh := sumSplit (fun S => if v∈S ∧ e ∉ inside H S then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,Finset.mem_univ,allEdgesInside,not_true_eq_false,
      and_false,if_false,zero_add] at hh
    exact hh.symm.trans (hb v e he)
  have htR : ∑ v,(q v:ℝ)=1 := by exact_mod_cast hunit
  obtain ⟨hd0,hFull,hzero⟩ := triangle_projected_rigidity H (fun v => (q v:ℝ)) htR
    (M07.V78.rational_cut3 H q (fun v => (hq v).1) hunit hbudget)
    F x hF (fun S _ => x_nn S) (x Finset.univ) d hd hQC hBC
  intro c hc
  have htagPos := agg_of_positive tags z hf.1 c hc
  have hwPos := agg_of_positive (triTagKind L ∘ tags) z hf.1 c hc
  change 0 < w (triTagKind L (tags c)) at hwPos
  rcases hcTag : tags c with v | e | t
  · exact Or.inl ⟨v,by simpa [hcTag,triTagKind,encodeMask] using (htag c hc).1⟩
  · rw [hcTag,triTagKind,he,hd0] at hwPos
    exact (lt_irrefl _ hwPos).elim
  · rcases t with v|S
    · change 0 < agg tags z (tags c) at htagPos
      rw [hcTag] at htagPos
      change 0 < y v at htagPos
      rw [hy,hd0] at htagPos
      exact (lt_irrefl _ htagPos).elim
    · change 0 < agg tags z (tags c) at htagPos
      rw [hcTag] at htagPos
      change 0 < x S at htagPos
      have hS : S=Finset.univ := by
        by_cases h : S = Finset.univ
        · exact h
        · exfalso
          have hmemF : S∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,htagPos⟩
          exact (ne_of_gt htagPos) (hzero S hmemF)
      have hLift : liftSet L (Finset.univ : Finset V) = Finset.univ := by
        ext u
        rcases u with ⟨v,j⟩
        simp [mem_liftSet_iff,allEdgesInside]
      exact Or.inr (by simpa [hcTag,triTagKind,encodeMask,hS,hLift,synthesis_univ_stars]
        using (htag c hc).1)

#print axioms literal_selector_optimal_support
end TIR2.V81.Triangle
