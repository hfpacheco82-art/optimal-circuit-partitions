import TIR3DoubleMate

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.V87 TIR2.V87.AM13 TIR2.V87.NetworkOpening
open TIR2.CP07.V99.AM11 TIR3.ActiveMass TIR3.IncidenceReduced
open TIR2.V88.Separators TIR2.V80 TIR2.AM13.Tree TIR3.DoubleCharge

namespace TIR3.ExactLocalPieces

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Network V E}
set_option linter.unusedSectionVars false

def pairAt (v : V) (j : Fin 3) : Finset (V × Fin 4) :=
  {(v,3),(v,j.castSucc)}

theorem unpack_double (D : Finset (V × Fin 4)) (v : V)
    (hs : (v,3) ∈ D) (hc : (atVertex D v).card = 2) :
    ∃ j : Fin 3, atVertex D v = pairAt v j := by
  classical
  have H : (v,3) ∈ atVertex D v := by simp [atVertex,hs]
  have C := Finset.card_erase_of_mem H
  rw [hc] at C
  obtain ⟨⟨w,k⟩,hp⟩ := Finset.card_pos.mp (by omega : 0 < ((atVertex D v).erase (v,3)).card)
  obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
  have eq : w = v := (Finset.mem_filter.mp hp).2
  subst w
  have k3 : k ≠ 3 := fun e => hn (congrArg (Prod.mk v) e)
  have hk : k.val < 3 := by
    have Hk := k.isLt
    have Q : k.val ≠ 3 := fun hh => k3 (Fin.ext hh)
    omega
  let j : Fin 3 := ⟨k.val,hk⟩
  have ij : j.castSucc = k := rfl
  refine ⟨j,?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · rw [pairAt,ij]
    exact Finset.insert_subset_iff.mpr ⟨H,Finset.singleton_subset_iff.mpr hp⟩
  · simp [pairAt,ij,hc,Ne.symm hn]

theorem pair_signature (L : Labelling G) (v : V) (j : Fin 3) (f : E) :
    (∑ p ∈ pairAt v j, signature L p f) = if L.port v j = f then 1 else 0 := by
  classical
  have ne : (j.castSucc : Fin 4) ≠ 3 := by
    intro hh
    have a := congrArg Fin.val hh
    have b := j.isLt
    change j.val = 3 at a
    omega
  have idx : (⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have nP : (v,(3 : Fin 4)) ≠ (v,j.castSucc) := fun h => ne (congrArg Prod.snd h).symm
  rw [pairAt,Finset.sum_insert (by simpa using nP),Finset.sum_singleton]
  by_cases h : L.port v j = f
  · have H : v ∈ G.ends f := (mem_ports G v f).mp (by
      rw [← L.onboard]; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,h⟩)
    simp [signature,h,H,ne,idx]
  · have H : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases vF : v ∈ G.ends f <;> simp [signature,h,ne,idx,vF,H]

theorem double_half (L : Labelling G) (D : Finset (V × Fin 4)) (v : V) (j : Fin 3)
    (h : atVertex D v = pairAt v j) (f : E) :
    (∑ p ∈ D, halfSig L v f p) = if L.port v j = f then 1 else 0 := by
  rw [← pair_signature L v j f,← h,atVertex,Finset.sum_filter]
  rfl

theorem same_half (L : Labelling G) (D : Finset (V × Fin 4)) (u v : V) (f : E)
    (uv : u ≠ v) (he : G.ends f = {u,v}) (hd : ∑ p ∈ D, signature L p f = 0) :
    (∑ p ∈ D, halfSig L u f p) = ∑ p ∈ D, halfSig L v f p := by
  have H := closed_row L f uv he (fromPointSet D)
  unfold halfAt at H
  rw [show toPointSet (fromPointSet D) = D from pointSetEquiv.right_inv _,hd] at H
  exact (by decide : ∀ a b : ZMod 2, 0 = a+b → a=b) _ _ H

theorem double_forces_residual (L : Labelling G) (C : I → Finset (V × Fin 4)) (z : I → ℝ)
    (q : E) (s t : V) (st : s ≠ t)
    (hq : G.ends q = {s,t}) (bc : Biconn (Adjacent G))
    (hcir : ∀ i, _root_.M08.V85.Circuit (openSig L q) (C i))
    (hbal : ∀ i, (∑ p ∈ C i, halfSig L s q p) = ∑ p ∈ C i, halfSig L t q p)
    (hz : ∀ i, 0 ≤ z i)
    (hcov : ∀ p : V × Fin 4, ∑ i, z i * (if p ∈ C i then 1 else 0) = 1)
    (hodd : ∀ v j, 1 ≤ ∑ i, z i * (if Odd ((row v j) ∩ C i).card then 1 else 0))
    (htight : mass L C z s q = 1)
    (opt : (∑ i, z i) = (Fintype.card V : ℝ) + 1)
    (i : I) (hi : 0 < z i) (u : V)
    (hd : (u,3) ∈ C i ∧ (atVertex (C i) u).card = 2) :
    ∃ (v : V) (j k : Fin 3), G.ends (L.port u j) = {u,v} ∧
      L.port u j = L.port v k ∧ L.port u j ≠ q ∧ SplitEdge (Adjacent G) u v ∧
      C i = pairAt u j ∪ pairAt v k := by
  classical
  have hne (p : I) := (hcir p).1
  have hopen (p : I) := (hcir p).2.1
  have closed (p : I) := TIR3.OpeningTransport.close_column L q s t st hq (C p) (hopen p) (hbal p)
  obtain ⟨j,hj⟩ := unpack_double (C i) u hd.1 hd.2
  let f := L.port u j
  have hu : u ∈ G.ends f := (mem_ports G u f).mp (by
    rw [← L.onboard]; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hc := Finset.card_erase_of_mem hu
  rw [G.loopless] at hc
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < ((G.ends f).erase u).card)
  obtain ⟨nvu,hv⟩ := Finset.mem_erase.mp hv
  have uv := nvu.symm
  have he : G.ends f = {u,v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩
    · simp [G.loopless,uv]
  have ha : (∑ p ∈ C i, halfSig L u f p) = 1 := by rw [double_half L _ _ _ hj,if_pos rfl]
  have hb := (same_half L (C i) u v f uv he (closed i f)).symm.trans ha
  have hvAct : active L v f (C i) = 1 := if_pos hb
  have huAct : active L u f (C i) = 1 := if_pos ha
  obtain ⟨e,w,ell,_,H⟩ := TIR3.DoubleMate.local_without_tight L C z q s t st hq bc hne
    hopen hbal hz hcov hodd htight opt i hi u hd v
  obtain ⟨a,ae⟩ := (ell.edge v).surjective ⟨f,(mem_ports G v f).mpr hv⟩
  have af := congrArg Subtype.val ae
  have hD := H a (by rw [af,hvAct]; norm_num)
  obtain ⟨k,hk⟩ := unpack_double (C i) v hD.1 hD.2
  have kf : L.port v k = f := by
    rw [double_half L _ _ _ hk] at hb
    by_contra hn
    simp [hn] at hb
  have nonT : ¬ (f = q ∨ ¬ SplitEdge (Adjacent G) u v) := by
    intro H
    have T := TIR3.GlobalTightness.all_noneligible_tight L C z q s t st hq bc hne
      hopen hbal hz hcov hodd htight opt f u v he H
    have N := TIR3.DoubleCharge.no_tight_edge L C z hne closed hz hcov
      ((reduced_incidence_iff L C z).mp hodd) opt bc i hi u hd f u v uv he T
    rw [huAct] at N
    norm_num at N
  refine ⟨v,j,k,he,kf.symm,fun eq => nonT (.inl eq),by
    by_contra hn; exact nonT (.inr hn),?_⟩
  have pair_sub (a : V) (l : Fin 3) (h : atVertex (C i) a = pairAt a l) : pairAt a l ⊆ C i :=
    h ▸ Finset.filter_subset _ _
  have dis : Disjoint (pairAt u j) (pairAt v k) := by
    rw [Finset.disjoint_left]
    intro p hp hQ
    have E (a : V) (l : Fin 3) (h : p ∈ pairAt a l) : p.1 = a := by
      simp only [pairAt,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> rfl
    exact uv ((E u j hp).symm.trans (E v k hQ))
  symm
  apply (hcir i).2.2 _ (Finset.union_subset (pair_sub u j hj) (pair_sub v k hk))
  · exact ⟨(u,3),by simp [pairAt]⟩
  · intro l
    change (∑ p ∈ pairAt u j ∪ pairAt v k, signature L p l.val) = 0
    rw [Finset.sum_union dis,pair_signature,pair_signature,kf]
    by_cases h : (L.port u) j = l.val <;> simp [f,h, show (1 : ZMod 2) + 1 = 0 by decide]

theorem trio_forces_trio (L : Labelling G) (q : E) (D : Finset (V × Fin 4)) (v : V)
    (hcir : _root_.M08.V85.Circuit (openSig L q) D)
    (h : ∀ j : Fin 4, j ≠ 3 → (v,j) ∈ D) :
    D = toPointSet (singleTrio v) := by
  classical
  have hh (w : V) (j : Fin 4) : (w,j) ∈ toPointSet (singleTrio v) ↔ w = v ∧ j ≠ 3 := by
    rw [mem_toPointSet]
    by_cases e : w = v
    · subst w
      simp only [singleTrio,if_pos rfl,true_and]
      fin_cases j <;> decide
    · simp [singleTrio,e,selected,zeroMask]
  symm
  apply hcir.2.2
  · rintro ⟨w,j⟩ hmem
    obtain ⟨rfl,hj⟩ := (hh w j).mp hmem
    exact h j hj
  · exact ⟨(v,0),(hh v 0).mpr ⟨rfl,by decide⟩⟩
  · have rel := (pointSet_zero_iff L (singleTrio v)).mpr (fun f a _ b _ => by
      rw [singleTrio_no_flag L v a,singleTrio_no_flag L v b])
    exact fun f => rel f.val

end TIR3.ExactLocalPieces

#print axioms TIR3.ExactLocalPieces.double_forces_residual
#print axioms TIR3.ExactLocalPieces.trio_forces_trio
