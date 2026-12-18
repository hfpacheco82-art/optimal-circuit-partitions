import M08V87Propagation

namespace TIR2.V87
open OpenIncidences

/-- At each vertex, the unique minority incidence is opposite the
two majority incidences. At ports its comparison is to a virtual neighbor. -/
structure BipolarData {V : Type*} (B : OpenIncidences V) where
  rank : V → ℕ
  order : Function.Injective rank
  minorityDown : V → Bool
  orientation : ∀ {v i w j}, B.mate v i w j →
    (rank w < rank v ↔ (if i = 0 then minorityDown v else !(minorityDown v)) = true)

section
variable {V : Type*} {B : OpenIncidences V}

def coherent (m : V → Fin 16) : Prop :=
  ∀ {v i w j}, B.mate v i w j → flag (m v) i = flag (m w) j

def closed (m : V → Fin 16) (B : OpenIncidences V) : Prop :=
  flag (m B.left) 0 = 0 ∧ flag (m B.right) 0 = 0

def hasFlag (m : Fin 16) : Prop := ∃ i : Fin 3, flag m i = 1

instance (m : Fin 16) : Decidable (hasFlag m) := by unfold hasFlag; infer_instance

private theorem eqFlagZero : ∀ (m : Fin 16) (i : Fin 3), flag m i ≠ 1 → flag m i = 0 := by decide
private theorem unflagged_zero_or_trio : ∀ m : Fin 16, ¬ hasFlag m → m = 0 ∨ m = 7 := by decide
private theorem endpoint_cost_ge : ∀ m : Fin 16, endpoint m → 2 ≤ price m := by decide

private lemma mate_of_closed_flag (m : V → Fin 16) (hc : closed m B)
    {v i} (hf : flag (m v) i = 1) : ∃ w j, B.mate v i w j := by
  classical
  by_contra hn
  obtain ⟨rfl,hp⟩ := (B.ports v i).mp hn
  rcases hp with h|h
  · rw [h,hc.1] at hf
    omega
  · rw [h,hc.2] at hf
    omega

private lemma endpoint_of_all_lt (o : BipolarData B) (m : V → Fin 16) {v : V}
    (hc : closed m B) (hex : hasFlag (m v))
    (hLt : ∀ {i w j}, B.mate v i w j → flag (m v) i = 1 → o.rank w < o.rank v) :
    endpoint (m v) := by
  have orient (i : Fin 3) (hne : flag (m v) i = 1) :
      (if i = 0 then o.minorityDown v else !(o.minorityDown v)) = true := by
    obtain ⟨w,j,hm⟩ := mate_of_closed_flag m hc hne
    exact (o.orientation hm).mp (hLt hm hne)
  cases hv : o.minorityDown v
  · have h0 : flag (m v) 0 = 0 := by
      apply eqFlagZero
      intro hh
      simpa [hv] using orient 0 hh
    left
    refine ⟨h0,?_⟩
    obtain ⟨i,hi⟩ := hex
    fin_cases i
    · change flag (m v) 0 = 1 at hi
      omega
    · exact .inl hi
    · exact .inr hi
  · have hg (i : Fin 3) (hi : i ≠ 0) : flag (m v) i = 0 := by
      apply eqFlagZero
      intro hh
      simpa [hi,hv] using orient i hh
    have h1 := hg 1 (by decide)
    have h2 := hg 2 (by decide)
    right
    refine ⟨?_,h1,h2⟩
    obtain ⟨i,hi⟩ := hex
    fin_cases i
    · exact hi
    · change flag (m v) 1 = 1 at hi
      omega
    · change flag (m v) 2 = 1 at hi
      omega

private lemma endpoint_of_all_gt (o : BipolarData B) (m : V → Fin 16) {v : V}
    (hc : closed m B) (hex : hasFlag (m v))
    (hGt : ∀ {i w j}, B.mate v i w j → flag (m v) i = 1 → o.rank v < o.rank w) :
    endpoint (m v) := by
  have orient (i : Fin 3) (hne : flag (m v) i = 1) :
      (if i = 0 then o.minorityDown v else !(o.minorityDown v)) = false := by
    obtain ⟨w,j,hm⟩ := mate_of_closed_flag m hc hne
    cases hh : (if i = 0 then o.minorityDown v else !(o.minorityDown v))
    · rfl
    · exact False.elim ((not_lt_of_ge (Nat.le_of_lt (hGt hm hne))) ((o.orientation hm).mpr hh))
  cases hv : o.minorityDown v
  · have hg (i : Fin 3) (hi : i ≠ 0) : flag (m v) i = 0 := by
      apply eqFlagZero
      intro hh
      simpa [hi,hv] using orient i hh
    have h1 := hg 1 (by decide)
    have h2 := hg 2 (by decide)
    right
    refine ⟨?_,h1,h2⟩
    obtain ⟨i,hi⟩ := hex
    fin_cases i
    · exact hi
    · change flag (m v) 1 = 1 at hi
      omega
    · change flag (m v) 2 = 1 at hi
      omega
  · have h0 : flag (m v) 0 = 0 := by
      apply eqFlagZero
      intro hh
      simpa [hv] using orient 0 hh
    left
    refine ⟨h0,?_⟩
    obtain ⟨i,hi⟩ := hex
    fin_cases i
    · change flag (m v) 0 = 1 at hi
      omega
    · exact .inl hi
    · exact .inr hi

variable [Fintype V] [DecidableEq V]

theorem closed_price_lower (o : BipolarData B) (m : V → Fin 16)
    (hshape : coherent (B := B) m) (hc : closed m B)
    (hne : ∃ v, m v ≠ 0) : 4 ≤ ∑ v, price (m v) := by
  classical
  let S := Finset.univ.filter (fun v => hasFlag (m v))
  have memS (v : V) : v ∈ S ↔ hasFlag (m v) := by simp [S]
  by_cases hn : S.Nonempty
  · obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image S o.rank hn
    obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image S o.rank hn
    have hse := endpoint_of_all_gt o m hc ((memS s).mp hs) (by
      intro i w j hmate hf
      have hw : w ∈ S := (memS w).mpr ⟨j, (hshape hmate).symm.trans hf⟩
      have hne : o.rank s ≠ o.rank w := fun he => B.loopless ((o.order he).symm ▸ hmate)
      exact lt_of_le_of_ne (hmin w hw) hne)
    have hte := endpoint_of_all_lt o m hc ((memS t).mp ht) (by
      intro i w j hmate hf
      have hw : w ∈ S := (memS w).mpr ⟨j, (hshape hmate).symm.trans hf⟩
      have hne : o.rank w ≠ o.rank t := fun he => B.loopless (o.order he ▸ hmate)
      exact lt_of_le_of_ne (hmax w hw) hne)
    obtain ⟨k,hkf⟩ := (memS s).mp hs
    obtain ⟨w,l,hw⟩ := mate_of_closed_flag m hc hkf
    have hws : w ∈ S := (memS w).mpr ⟨l, (hshape hw).symm.trans hkf⟩
    have hst : s ≠ t := by
      intro he
      have hr : o.rank s = o.rank w := le_antisymm (hmin w hws) (he ▸ hmax w hws)
      exact B.loopless ((o.order hr).symm ▸ hw)
    have hs2 := endpoint_cost_ge _ hse
    have ht2 := endpoint_cost_ge _ hte
    have hss := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({s,t} : Finset V) ⊆ Finset.univ from Finset.subset_univ _)
      (f := fun v => price (m v)) (by intro a _ _; omega)
    rw [Finset.sum_insert (by simpa using hst), Finset.sum_singleton] at hss
    dsimp only at hss
    omega
  · obtain ⟨v,hv⟩ := hne
    have hh : ¬ hasFlag (m v) := fun hv => hn ⟨v,(memS v).mpr hv⟩
    have hm := (unflagged_zero_or_trio _ hh).resolve_left hv
    have hs : price (m v) ≤ ∑ v, price (m v) :=
      Finset.single_le_sum (f := fun a => price (m a)) (fun a _ => Nat.zero_le _) (Finset.mem_univ v)
    rwa [hm,show price 7 = 4 by decide] at hs

/-- Every price-one closed column is supported on just the permitted local
slices. This proves extraction of the support assumption of `Raw` from the
literal bipolar certificate, instead of assuming it. -/
theorem tight_closed_support (o : BipolarData B) (m : V → Fin 16)
    (hshape : coherent (B := B) m) (hc : closed m B)
    (htotal : ∑ v, price (m v) = 4) : ∀ v, m v ∈ allowedMasks := by
  classical
  let S := Finset.univ.filter (fun v => hasFlag (m v))
  have memS (v : V) : v ∈ S ↔ hasFlag (m v) := by simp [S]
  by_cases hn : S.Nonempty
  · obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image S o.rank hn
    obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image S o.rank hn
    have hse := endpoint_of_all_gt o m hc ((memS s).mp hs) (by
      intro i w j hmate hf
      have hw : w ∈ S := (memS w).mpr ⟨j, (hshape hmate).symm.trans hf⟩
      have hne : o.rank s ≠ o.rank w := fun he => B.loopless ((o.order he).symm ▸ hmate)
      exact lt_of_le_of_ne (hmin w hw) hne)
    have hte := endpoint_of_all_lt o m hc ((memS t).mp ht) (by
      intro i w j hmate hf
      have hw : w ∈ S := (memS w).mpr ⟨j, (hshape hmate).symm.trans hf⟩
      have hne : o.rank w ≠ o.rank t := fun he => B.loopless (o.order he ▸ hmate)
      exact lt_of_le_of_ne (hmax w hw) hne)
    obtain ⟨k,hkf⟩ := (memS s).mp hs
    obtain ⟨w,l,hw⟩ := mate_of_closed_flag m hc hkf
    have hws : w ∈ S := (memS w).mpr ⟨l, (hshape hw).symm.trans hkf⟩
    have hst : s ≠ t := by
      intro he
      have hr : o.rank s = o.rank w := le_antisymm (hmin w hws) (he ▸ hmax w hws)
      exact B.loopless ((o.order hr).symm ▸ hw)
    have htwo : price (m s) + price (m t) ≤ 4 := by
      have hss := Finset.sum_le_sum_of_subset_of_nonneg
        (show ({s,t} : Finset V) ⊆ Finset.univ from Finset.subset_univ _)
        (f := fun v => price (m v)) (by intro a _ _; omega)
      rwa [Finset.sum_insert (by simpa using hst), Finset.sum_singleton,htotal] at hss
    have hs2 := endpoint_cost_ge _ hse
    have ht2 := endpoint_cost_ge _ hte
    have ends {v} (h : endpoint (m v)) (hp : price (m v) = 2) : m v ∈ allowedMasks := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_union.mpr (.inr ((table_endpoint _).mp ⟨hp,h⟩))
    intro v
    by_cases hvs : v = s
    · subst v
      exact ends hse (by omega)
    by_cases hvt : v = t
    · subst v
      exact ends hte (by omega)
    have hss := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({v,s,t} : Finset V) ⊆ Finset.univ from Finset.subset_univ _)
      (f := fun v => price (m v)) (by intro a _ _; omega)
    rw [Finset.sum_insert (by simp [hvs,hvt]), Finset.sum_insert (by simpa using hst),
      Finset.sum_singleton,htotal] at hss
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union.mpr (.inl ((table_zero _).mp (by omega)))
  · intro v
    have hh : ¬ hasFlag (m v) := fun hv => hn ⟨v,(memS v).mpr hv⟩
    rcases unflagged_zero_or_trio _ hh with hz|hz
    · rw [hz]; decide
    · rw [hz]; decide

theorem tight_pass_support (m : V → Fin 16) (htotal : ∑ v, price (m v) = 0) :
    ∀ v, m v ∈ zeroMasks := by
  intro v
  have hs : price (m v) ≤ ∑ a, price (m a) :=
    Finset.single_le_sum (f := fun a => price (m a)) (fun a _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [htotal] at hs
  exact (table_zero _).mp (by omega)

end
end TIR2.V87
