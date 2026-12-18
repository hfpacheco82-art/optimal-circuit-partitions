import M06V73Exits
import M05V72Obstruction

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core M05.V72
namespace M06.V73
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) {r : V → ℝ} (D : OptimalData G r)

theorem cut_port_erase (S : Finset V) (v : V) (e : E) (hv : v ∈ S)
    (hp : e ∈ ports G v) (he : e ∈ cut G S) (hmin : 2 ≤ subdegree G (inside G S) v) :
    inside G S ∩ ports G v = (ports G v).erase e := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨hj,hjp⟩ := Finset.mem_inter.mp hj
    apply Finset.mem_erase.mpr
    refine ⟨?_,hjp⟩
    rintro rfl
    have hh := (mem_inside_iff_endpoints G).mp hj
    have hx : (S ∩ G.ends j).card = 1 := (Finset.mem_filter.mp he).2
    rw [Finset.inter_eq_right.mpr hh,G.loopless] at hx
    omega
  · have hc : (ports G v).card = 3 := G.cubic v
    rw [Finset.card_erase_of_mem hp,hc]
    exact hmin

theorem cut_missing_end (S : Finset V) (v w : V) (e : E)
    (hvw : G.ends e = {v,w}) (hv : v ∈ S) (he : e ∈ cut G S) : w ∉ S := by
  intro hw
  have hh : G.ends e ⊆ S := by
    rw [hvw,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hv,hw⟩
  have hx : (S ∩ G.ends e).card = 1 := (Finset.mem_filter.mp he).2
  rw [Finset.inter_eq_right.mpr hh,G.loopless] at hx
  omega

theorem port_ends (v : V) (e : E) (h : e ∈ ports G v) :
    ∃ w, w ≠ v ∧ G.ends e = {v,w} := by
  have hv := (mem_ports G v e).mp h
  have hc : ((G.ends e).erase v).card = 1 := by rw [Finset.card_erase_of_mem hv,G.loopless]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  have hmem : w ∈ (G.ends e).erase v := by simp [hw]
  exact ⟨w,(Finset.mem_erase.mp hmem).1,by rw [← Finset.insert_erase hv,hw]⟩

theorem selected_port_sum (v : V) (f : E → ℝ) :
    ∑ e ∈ ports G v, f e = f (D.sels v 0) + f (D.sels v 1) + f (D.sels v 2) := by
  have hs : Finset.univ.image (D.sels v) = ports G v := by
    ext e
    constructor
    · intro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact D.memPort v i
    · intro he
      obtain ⟨i,rfl⟩ := D.ontoPort v e he
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [← hs,Finset.sum_image (fun _ _ _ _ h => D.faithful v h)]
  simp [Fin.sum_univ_succ,add_assoc]

theorem of_three_cuts (budget : ∀ U, eligible G U → 6 ≤ cost G r U) (hr : ∀ v, 0 < r v)
    (v : V) (A B C : Finset V)
    (hA : eligible G A) (hB : eligible G B) (hC : eligible G C)
    (hsa : cost G r A = 6) (hsb : cost G r B = 6) (hsc : cost G r C = 6)
    (hva : v ∈ A) (hvb : v ∈ B) (hvc : v ∈ C)
    (ka : D.sels v 2 ∈ cut G A) (kb : D.sels v 1 ∈ cut G B) (kc : D.sels v 0 ∈ cut G C) :
    2 * r v + (∑ e ∈ ports G v, ∑ u ∈ (G.ends e).erase v, r u) ≤ 1 / 2 ∧
    (2 * r v + (∑ e ∈ ports G v, ∑ u ∈ (G.ends e).erase v, r u) = 1 / 2 →
      ∃ a b c, G.ends (D.sels v 0) = {v,a} ∧ G.ends (D.sels v 1) = {v,b} ∧
        G.ends (D.sels v 2) = {v,c} ∧ A ∩ B = {v,a} ∧ A ∩ C = {v,b} ∧ B ∩ C = {v,c}) := by
  obtain ⟨a,an,pa⟩ := port_ends G v _ (D.memPort v 0)
  obtain ⟨b,bn,pb⟩ := port_ends G v _ (D.memPort v 1)
  obtain ⟨c,cn,pc⟩ := port_ends G v _ (D.memPort v 2)
  have ij (i j : Fin 3) (h : i ≠ j) : D.sels v i ≠ D.sels v j :=
    fun h' => h (D.faithful v h')
  have ea := cut_port_erase G A v _ hva (D.memPort v 2) ka (hA.2.2 _ hva)
  have eb := cut_port_erase G B v _ hvb (D.memPort v 1) kb (hB.2.2 _ hvb)
  have ec := cut_port_erase G C v _ hvc (D.memPort v 0) kc (hC.2.2 _ hvc)
  have yes (S : Finset V) (i j : Fin 3) (h : i ≠ j) (w : V) (hp : G.ends (D.sels v i) = {v,w})
      (hs : inside G S ∩ ports G v = (ports G v).erase (D.sels v j)) : w ∈ S := by
    have H := Finset.mem_erase.mpr ⟨ij i j h,D.memPort v i⟩
    rw [← hs] at H
    exact (mem_inside_iff_endpoints G).mp (Finset.mem_inter.mp H).1 (by simp [hp])
  have ha : a ∈ A ∩ B := Finset.mem_inter.mpr ⟨yes A 0 2 (by decide) a pa ea,yes B 0 1 (by decide) a pa eb⟩
  have hb : b ∈ A ∩ C := Finset.mem_inter.mpr ⟨yes A 1 2 (by decide) b pb ea,yes C 1 0 (by decide) b pb ec⟩
  have hc : c ∈ B ∩ C := Finset.mem_inter.mpr ⟨yes B 2 1 (by decide) c pc eb,yes C 2 0 (by decide) c pc ec⟩
  obtain ⟨H,Ht⟩ := three_exits_bound G r hr budget A B C v a b c _ _ _ pa pb pc
    (ij 0 1 (by decide)) (ij 0 2 (by decide)) (ij 1 2 (by decide))
    hA hB hC hsa hsb hsc hva hvb hvc
    ha (cut_missing_end G C v a _ pa hvc kc) hb (cut_missing_end G B v b _ pb hvb kb)
    hc (cut_missing_end G A v c _ pc hva ka)
  have single (w : V) (h : w ≠ v) : ({v,w} : Finset V).erase v = {w} := by
    rw [Finset.erase_insert (by simpa using h.symm)]
  rw [selected_port_sum G D,pa,pb,pc,single a an,single b bn,single c cn,
    Finset.sum_singleton,Finset.sum_singleton,Finset.sum_singleton]
  refine ⟨by linarith,?_⟩
  intro ht
  obtain ⟨h₁,h₂,h₃⟩ := Ht (by linarith)
  exact ⟨a,b,c,rfl,rfl,rfl,h₁,h₂,h₃⟩

theorem local_noncanonical_price (hr : ∀ v, 0 < r v) (cap : ∀ v, r v ≤ 1/6)
    (total : ∑ v,r v = 1) (budget : ∀ U, eligible G U → 6 ≤ cost G r U)
    (hn : 6 < Fintype.card V) (hne : ¬ Canonical G D) :
    ∀ v, 2 * r v + (∑ e ∈ ports G v, ∑ u ∈ (G.ends e).erase v, r u) ≤ 1/2 := by
  obtain ⟨_,v0,hpos,hcov⟩ := noncanonical_obstruction G D hr cap total budget hn hne
  intro v
  obtain ⟨A,hA,hAp,_,hAv,hAc⟩ := hcov v 2
  obtain ⟨B,hB,hBp,_,hBv,hBc⟩ := hcov v 1
  obtain ⟨C,hC,hCp,_,hCv,hCc⟩ := hcov v 0
  obtain ⟨eA,sA⟩ := D.sat A hA hAp
  obtain ⟨eB,sB⟩ := D.sat B hB hBp
  obtain ⟨eC,sC⟩ := D.sat C hC hCp
  exact (of_three_cuts G D budget hr v A B C eA eB eC sA sB sC hAv hBv hCv hAc hBc hCc).1

#print axioms M06.V73.of_three_cuts
#print axioms M06.V73.local_noncanonical_price
end M06.V73
