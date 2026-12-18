import V57FlagGeometry
import V57Triangles
import V57Diamond
import V57Price

open scoped BigOperators symmDiff

namespace TIR2.V57.Geometry

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E)
variable (S : Finset V) (K : Finset (V × Finset E))

abbrev ValidCorners := ∀ k ∈ K, Corner (toCubicPorts G) k.1 k.2
abbrev ZeroHits := ∀ e, Even (allHits G S K e)

def HasTriangle : Prop := ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  Adj (toCubicPorts G) x y ∧ Adj (toCubicPorts G) x z ∧ Adj (toCubicPorts G) y z

theorem no_triangle_no_diamond (h : ¬ HasTriangle G) : ¬ HasDiamond G := by
  rintro ⟨a,b,c,d,hab,hcd,hca,hcb,hda,hdb,hab',hac,had,hbc,hbd⟩
  have P {u v : V} (h : Incident G u v) : Adj (toCubicPorts G) u v :=
    h.elim fun e he => ⟨e,(mem_ports G u e).mpr he.1,(mem_ports G v e).mpr he.2⟩
  exact h ⟨a,b,c,hab,hca.symm,hcb.symm,P hab',P hac,P hbc⟩

private theorem flags_single_center
    (v : V) (hS : S = ∅) (hcenter : ∀ k ∈ K, k.1 = v)
    (hz : ZeroHits G S K) : flags G S K = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨u,hu,ho⟩ : ∃ w ∈ G.ends e, Odd (localHits G S K w e) := by
    simpa [flags] using he
  by_cases hv : u = v
  · have eq : localHits G S K u e = allHits G S K e := by
      unfold localHits allHits
      simp only [hS,Finset.not_mem_empty,false_and,if_false,Finset.sum_empty,add_zero]
      exact Finset.sum_congr rfl fun k hk => by simp [hv,hcenter k hk]
    rw [eq] at ho
    exact (Nat.not_odd_iff_even.mpr (hz e)) ho
  · have eq : localHits G S K u e = 0 := by
      unfold localHits
      simp only [hS,Finset.not_mem_empty,false_and,if_false,add_zero]
      exact Finset.sum_eq_zero fun k hk => by simp [hcenter k hk,Ne.symm hv]
    simp [eq] at ho

theorem three_corners_actual (hK : K.card = 3) (hS : S = ∅)
    (hvalid : ValidCorners G K) (hz : ZeroHits G S K) :
    (∃ v, ∀ k ∈ K, k.1 = v) ∨ HasTriangle G := by
  classical
  obtain ⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,h1,h2,h3,hc⟩ := Finset.card_eq_three.mp hK
  obtain ⟨ha,hb,hcc⟩ : Corner (toCubicPorts G) a A ∧
      Corner (toCubicPorts G) b B ∧ Corner (toCubicPorts G) c C :=
    ⟨hvalid (a,A) (by simp [hc]), hvalid (b,B) (by simp [hc]),hvalid (c,C) (by simp [hc])⟩
  have proofX : A ∆ B = C := by
    ext e
    have H := hz e
    unfold allHits at H
    rw [hc,Finset.sum_insert (by simpa using And.intro h1 h2),
      Finset.sum_insert (by simpa using h3),Finset.sum_singleton,hS,Finset.sum_empty,add_zero] at H
    simp only [Finset.mem_symmDiff]
    by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> by_cases hC : e ∈ C <;>
      norm_num [hA,hB,hC,Nat.even_iff] at H ⊢
  rcases three_corners _ ha hb hcc proofX with ⟨p,q⟩ | ⟨hxy,hxz,hyz,h4,h5,h6,_⟩
  · left
    refine ⟨a,?_⟩
    intro k hk
    simp only [hc,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with h|h|h <;> subst k <;> simp_all
  · exact Or.inr ⟨a,b,c,hxy,hxz,hyz,h4,h5,h6⟩

theorem two_star_two_corner_actual (hK : K.card = 2) (hS : S.card = 2)
    (hvalid : ValidCorners G K) (hz : ZeroHits G S K) :
    HasDiamond G ∨
      ∃ (a b : V) (d : E), a ≠ b ∧ S = {a,b} ∧
        ports G a ∩ ports G b = {d} ∧
        K = {(a,(ports G a).erase d),(b,(ports G b).erase d)} := by
  classical
  obtain ⟨⟨x,A⟩,⟨y,B⟩,hk,HK⟩ := Finset.card_eq_two.mp hK
  obtain ⟨a,b,hab,HS⟩ := Finset.card_eq_two.mp hS
  have ha := hvalid (x,A) (by simp [HK])
  have hb := hvalid (y,B) (by simp [HK])
  have proofX : ports G a ∆ ports G b = A ∆ B := by
    ext e
    have H := hz e
    unfold allHits at H
    rw [HK,Finset.sum_insert (by simpa using hk),Finset.sum_singleton,
      HS,Finset.sum_insert (by simpa using hab),Finset.sum_singleton] at H
    simp only [Finset.mem_symmDiff,mem_ports]
    by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;>
      by_cases hC : a ∈ G.ends e <;> by_cases hD : b ∈ G.ends e <;>
      norm_num [hA,hB,hC,hD,Nat.even_iff] at H ⊢
  rcases two_star_two_corner (toCubicPorts G) hab ha hb proofX with ⟨d,hint,hh⟩ | h
  · right
    change ports G a ∩ ports G b = {d} at hint
    rcases hh with ⟨hx,hy,hA,hB⟩ | ⟨hx,hy,hA,hB⟩
    · exact ⟨a,b,d,hab,HS,hint,by dsimp [toCubicPorts] at hx hy hA hB; rw [HK,hx,hy,hA,hB]⟩
    · exact ⟨a,b,d,hab,HS,hint,by dsimp [toCubicPorts] at hx hy hA hB; rw [HK,hx,hy,hA,hB]; exact Finset.pair_comm _ _⟩
  · exact Or.inl (diamond_from_noncanonical G a b h hab)

theorem canonical_flags {a b : V} {d : E} (hne : a ≠ b)
    (hi : ports G a ∩ ports G b = {d})
    (hS : S = {a,b}) (hK : K = {(a,(ports G a).erase d),(b,(ports G b).erase d)}) :
    flags G S K = {d} := by
  have hD : d ∈ ports G a ∩ ports G b := by rw [hi]; simp
  have ha := (mem_ports G a d).mp (Finset.mem_inter.mp hD).1
  have hb := (mem_ports G b d).mp (Finset.mem_inter.mp hD).2
  have hd : (a,(ports G a).erase d) ≠ (b,(ports G b).erase d) :=
    fun h => hne (congrArg Prod.fst h)
  have hits (v : V) (e : E) (he : v ∈ G.ends e) :
      Odd (localHits G S K v e) ↔ e = d ∧ (v = a ∨ v = b) := by
    unfold localHits
    rw [hK,Finset.sum_insert (by simpa using hd),Finset.sum_singleton,hS]
    simp only [Prod.fst,Prod.snd,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase,mem_ports]
    by_cases hA : v = a
    · subst v
      by_cases h : e=d <;> norm_num [h,he,hne,Ne.symm hne,ha,hb,Nat.odd_iff]
    by_cases hB : v = b
    · subst v
      by_cases h : e=d <;> norm_num [h,he,hne,Ne.symm hne,ha,hb,Nat.odd_iff]
    · simp [hA,hB,Ne.symm hA,Ne.symm hB]
  ext e
  constructor
  · intro he
    obtain ⟨v,hv,ho⟩ : ∃ v ∈ G.ends e, Odd (localHits G S K v e) := by
      simpa [flags] using he
    exact Finset.mem_singleton.mpr ((hits v e hv).mp ho).1
  · intro he
    have h := Finset.mem_singleton.mp he
    subst e
    simp only [flags,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨a,ha,(hits a d ha).mpr ⟨rfl,Or.inl rfl⟩⟩

theorem four_star_corner_actual (hK : K.card = 1) (hS : S.card = 4)
    (hvalid : ValidCorners G K) (hz : ZeroHits G S K) : HasDiamond G := by
  obtain ⟨⟨v,A⟩,hA⟩ := Finset.card_eq_one.mp hK
  have hp := hvalid (v,A) (by simp [hA])
  have H : cut G S = A := by
    ext e
    have h := hz e
    unfold allHits at h
    rw [hA,Finset.sum_singleton,← Finset.sum_filter,Finset.filter_mem_eq_inter] at h
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    have ha := Finset.card_le_card (Finset.inter_subset_right : S ∩ G.ends e ⊆ G.ends e)
    rw [G.loopless] at ha
    simp only [cut,Finset.mem_filter,Finset.mem_univ,true_and]
    have cas : (S∩G.ends e).card = 0 ∨ (S∩G.ends e).card = 1 ∨ (S∩G.ends e).card = 2 := by omega
    rcases cas with ht|ht|ht <;> by_cases H : e ∈ A <;> norm_num [ht,H,Nat.even_iff] at h ⊢
  exact four_stars_one_corner_forces_diamond G S hS v A hp H

theorem pure_stars_actual [Fintype V] (hK : K = ∅) (hne : S.Nonempty)
    (hx : ZeroHits G S K)
    (conn : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → (cut G A).Nonempty) :
    S = Finset.univ := by
  apply pure_stars_global G conn hne
  intro e
  have h := hx e
  simp only [allHits,hK,Finset.sum_empty,zero_add] at h
  have he : (∑ v ∈ S, if v ∈ G.ends e then (1:ZMod 2) else 0) =
      (((∑ v ∈ S, if v ∈ G.ends e then (1:ℕ) else 0) : ℕ) : ZMod 2) := by
    push_cast
    exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
  rw [he]
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (Even.two_dvd h)

theorem tight_without_triangle_flags [Fintype V]
    (hn : 6 < Fintype.card V) (hG : ¬ HasTriangle G)
    (conn : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → (cut G A).Nonempty)
    (hvalid : ValidCorners G K) (hz : ZeroHits G S K)
    (hprice : price K.card S.card = 0) :
    flagResidual (flags G S K).card S.card = 0 := by
  have st := star_count_even G S K hvalid hz
  rcases tight_catalogue _ _ st hprice with ⟨hc,ht⟩|⟨hc,ht⟩|⟨hc,ht⟩|⟨hc,ht⟩
  · have hEmpty := Finset.card_eq_zero.mp ht
    rcases three_corners_actual G S K hc hEmpty hvalid hz with ⟨v,h⟩|h
    · rw [flags_single_center G S K v hEmpty h hz,ht]
      norm_num [flagResidual]
    · exact False.elim (hG h)
  · rcases two_star_two_corner_actual G S K hc ht hvalid hz with h|⟨a,b,d,hne,hS,hi,hK⟩
    · exact False.elim (no_triangle_no_diamond G hG h)
    · rw [canonical_flags G S K hne hi hS hK,ht]
      norm_num [flagResidual]
  · exact False.elim (no_triangle_no_diamond G hG
      (four_star_corner_actual G S K hc ht hvalid hz))
  · have hS := pure_stars_actual G S K (Finset.card_eq_zero.mp hc)
      (Finset.card_pos.mp (by omega)) hz conn
    rw [hS,Finset.card_univ] at ht
    omega

end TIR2.V57.Geometry

#print axioms TIR2.V57.Geometry.three_corners_actual
#print axioms TIR2.V57.Geometry.two_star_two_corner_actual
#print axioms TIR2.V57.Geometry.canonical_flags
#print axioms TIR2.V57.Geometry.four_star_corner_actual
#print axioms TIR2.V57.Geometry.pure_stars_actual
#print axioms TIR2.V57.Geometry.tight_without_triangle_flags
