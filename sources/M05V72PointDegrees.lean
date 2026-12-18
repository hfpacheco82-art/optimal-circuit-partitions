import M05V72Face

open scoped BigOperators
namespace M05.V72

variable {I : Type*} [Fintype I]

/-- These are reads of the literal tight columns: a local corner trio,
an edge column per port, and the support columns.  A support column at a
vertex either selects one omitted-port corner or selects its star. -/
noncomputable def supportCover (w : I → ℝ) (here : I → Bool) : ℝ :=
  ∑ c, if here c then w c else 0
noncomputable def supportBoundary (w : I → ℝ) (here : I → Bool) (next : I → Fin 3 → Bool) (i : Fin 3) : ℝ :=
  ∑ c, if here c && !next c i then w c else 0
noncomputable def supportStar (w : I → ℝ) (here : I → Bool) (next : I → Fin 3 → Bool) : ℝ :=
  ∑ c, if here c && next c 0 && next c 1 && next c 2 then w c else 0
noncomputable def supportFlag (w : I → ℝ) (here : I → Bool) (next : I → Fin 3 → Bool) (i : Fin 3) : ℝ :=
  ∑ c, if here c && next c i then w c else 0

def atMostOneOmission (here : I → Bool) (next : I → Fin 3 → Bool) : Prop :=
  ∀ c, here c = true → (next c 0 = true ∨ next c 1 = true) ∧
    (next c 0 = true ∨ next c 2 = true) ∧ (next c 1 = true ∨ next c 2 = true)

theorem support_flag_identity (w : I → ℝ) (here : I → Bool) (next : I → Fin 3 → Bool) (i : Fin 3) :
    supportFlag w here next i = supportCover w here - supportBoundary w here next i := by
  unfold supportFlag supportCover supportBoundary
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  cases h : here c <;> cases hn : next c i <;> simp [h,hn]

theorem support_star_identity (w : I → ℝ) (here : I → Bool) (next : I → Fin 3 → Bool)
    (om : atMostOneOmission here next) :
    supportStar w here next = supportCover w here - ∑ i, supportBoundary w here next i := by
  unfold supportStar supportCover supportBoundary
  rw [Fin.sum_univ_three,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  cases h : here c
  · simp [h]
  · have H := om c h
    cases h0 : next c 0 <;> cases h1 : next c 1 <;> cases h2 : next c 2 <;>
      simp_all

noncomputable def localFromTightColumns (w : I → ℝ) (here : I → Bool) (next : I → Fin 3 → Bool)
    (l : ℝ) (d : Fin 3 → ℝ) (hnw : ∀ c, 0 ≤ w c) (hnd : ∀ i, 0 ≤ d i)
    (om : atMostOneOmission here next)
    (corn : ∀ i, l + d i + supportBoundary w here next i = 1)
    (star : (∑ i, d i) + supportStar w here next = 1)
    (odd : ∀ i, 1 ≤ supportFlag w here next i + d i) : VertexFace := by
  have hn (i : Fin 3) : 0 ≤ supportBoundary w here next i := by
    unfold supportBoundary
    apply Finset.sum_nonneg
    intro c _
    split <;> simp_all [hnw]
  refine {
    l := l
    q := supportCover w here
    b := supportBoundary w here next
    d := d
    T := fun i => supportFlag w here next i + d i
    l_le := ?_
    d_nonneg := hnd
    b_nonneg := hn
    T_ge := odd
    corner := ?_
    star := ?_
    selector := ?_ }
  · linarith [corn 0,hn 0,hnd 0]
  · exact fun i => by linarith [corn i]
  · linarith [support_star_identity w here next om]
  · exact fun i => by rw [support_flag_identity w here next i]

theorem localFromTightColumns_reads (w : I → ℝ) (here : I → Bool) (next : I → Fin 3 → Bool)
    (l : ℝ) (d : Fin 3 → ℝ) (hnw : ∀ c, 0 ≤ w c) (hnd : ∀ i, 0 ≤ d i)
    (om : atMostOneOmission here next)
    (corn : ∀ i, l + d i + supportBoundary w here next i = 1)
    (star : (∑ i, d i) + supportStar w here next = 1)
    (odd : ∀ i, 1 ≤ supportFlag w here next i + d i) :
    let F := localFromTightColumns w here next l d hnw hnd om corn star odd
    (F.l = l) ∧ (F.q = supportCover w here) ∧ (∀ i, F.b i = supportBoundary w here next i ∧
      F.d i = d i ∧ F.T i = supportFlag w here next i + d i) :=
  ⟨rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩

end M05.V72
