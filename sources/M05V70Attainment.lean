import M05V70Rigidity
import M05V70Rows
import Mathlib.Data.Real.Basic
import M04V62OddPartition
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

theorem coherent_iff_zero_syndrome (m : V → Mask) :
    coherent L m ↔
      ∀ e : E, Even (∑ v, if e∈localActive L m v then (1:ℕ) else 0) := by
  classical
  have H (e : E) : (∑ v, if e∈localActive L m v then (1:ℕ) else 0) =
      ∑ v∈G.ends e, if e∈localActive L m v then (1:ℕ) else 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have H' : e ∉ localActive L m v := fun h => hv (local_active_end L m v h)
    simp [H']
  constructor
  · intro hm e
    obtain ⟨u,v,huv,hh⟩ := Finset.card_eq_two.mp (G.loopless e)
    have h := hm e u (by simp [hh]) v (by simp [hh])
    rw [H e,hh,Finset.sum_insert (by simp [huv]),Finset.sum_singleton]
    by_cases H' : e∈localActive L m u <;> simp [H',← h]
  · intro hz e u hu v hv
    by_cases hn : u=v
    · simp [hn]
    have K : G.ends e = {u,v} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff,hu,hv]
      · simp [G.loopless,Finset.card_pair hn]
    have hh := hz e
    rw [H e,K,Finset.sum_insert (by simp [hn]),Finset.sum_singleton] at hh
    by_cases A : e∈localActive L m u <;> by_cases B : e∈localActive L m v <;>
      norm_num [A,B,Nat.even_iff] at hh ⊢

theorem singleTrio_minimal (a : V) : minimal L (singleTrio a) := by
  classical
  refine ⟨fun e u _ v _ => by rw [singleTrio_no_flag L a u,singleTrio_no_flag L a v],
    ⟨a,by simp [singleTrio,cornerTrio,zeroMask]⟩,?_⟩
  intro m hm hc hne
  have off (v : V) (hv : v≠a) : m v = zeroMask :=
    sub_zero_eq _ (by simpa [singleTrio,hv] using hm v)
  have he : t (m a) = 0 := by
    by_cases hh : t (m a) = 0
    · exact hh
    · exfalso
      have hh' : 0 < (localActive L m a).card := by rw [local_active_card]; omega
      obtain ⟨e,he⟩ := Finset.card_pos.mp hh'
      obtain ⟨u,v,huv,hend⟩ := Finset.card_eq_two.mp (G.loopless e)
      have ha := local_active_end L m a he
      have ha' : a=u ∨ a=v := by simpa [hend] using ha
      have H (x : V) (hx : x≠a) (hxe : x∈G.ends e) : False := by
        have Lx : localActive L m x = localActive L (fun _ => zeroMask) x := by
          simp [localActive,off x hx]
        have inX := (hc e a ha x hxe).mp he
        rw [Lx,local_active_zero] at inX
        exact Finset.not_mem_empty e inX
      rcases ha' with rfl|rfl
      · exact H v huv.symm (by simp [hend])
      · exact H u huv (by simp [hend])
  have haNe : m a ≠ zeroMask := by
    obtain ⟨v,hv⟩ := hne
    by_cases hv' : v=a
    · simpa [hv'] using hv
    · exact (hv (off v hv')).elim
  have hmFull := ((zero_flags_masks (m a)).mp he).resolve_left haNe
  funext v
  by_cases hv : v=a
  · simpa [singleTrio,hv] using hmFull
  · rw [off v hv]
    simp [singleTrio,hv]

theorem allStars_minimal (hne : (Finset.univ : Finset V).Nonempty)
    (hc : cutConnected G Finset.univ Finset.univ) : minimal L (fun _ => starMask) := by
  have H := synthesis_minimal L Finset.univ Finset.univ (by rw [allEdgesInside (G:=G)]) hne hc (by
    intro v _
    unfold subdegree
    simpa [ports,G.cubic])
  have hf : synthesis L (Finset.univ : Finset E) = (fun _ => starMask) := by
    funext v
    simp [synthesis,buildMask]
  rwa [hf] at H

def partitionCols : Option V → V → Mask
  | none => fun _ => starMask
  | some v => singleTrio v

def owner (p : V × Fin 4) : Option V := if p.2 = 3 then none else some p.1

theorem partition_owns (p : V × Fin 4) (c : Option V) :
    selected (partitionCols c p.1) p.2 = true ↔ owner p = c := by
  obtain ⟨v,i⟩ := p
  cases c with
  | none => fin_cases i <;> simp [owner,partitionCols,starMask,selected] <;> decide
  | some w =>
    by_cases h : v=w
    · subst v
      fin_cases i <;> simp [owner,partitionCols,singleTrio,cornerTrio,selected] <;> decide
    · fin_cases i <;> simp [owner,partitionCols,singleTrio,h,zeroMask,selected] <;> decide

theorem degreePartition (p : V × Fin 4) :
    (∑ c : Option V, if p ∈ pointColumn partitionCols c then (1:ℝ) else 0)=1 := by
  classical
  simp only [pointColumn,Finset.mem_filter,Finset.mem_univ,true_and,partition_owns]
  rw [Finset.sum_eq_single (owner p)]
  · simp
  · intro c hc h
    simp [Ne.symm h]
  · simp

theorem oddPartition (H : Finset (V × Fin 4)) (h : Odd H.card) :
    1 ≤ ∑ c : Option V, (if Odd (H ∩ pointColumn partitionCols c).card then (1:ℝ) else 0) := by
  classical
  have hh : (∑ p : V × Fin 4, if decide (p∈H) then (1:ℕ) else 0) % 2 = 1 := by
    rw [Nat.odd_iff] at h
    simp only [decide_eq_true_eq,← Finset.sum_filter]
    simpa using h
  obtain ⟨c,hc⟩ := TIR2.Amigo04.Triangle.partition_odd owner
    (fun p : V × Fin 4 => decide (p∈H)) hh
  have hC : (H∩pointColumn partitionCols c) =
      Finset.univ.filter (fun p : V × Fin 4 => p∈H ∧ owner p=c) := by
    ext x; simp [pointColumn,partition_owns]
  have hc' : Odd (H∩pointColumn partitionCols c).card := by
    rw [hC,Nat.odd_iff]
    simp only [decide_eq_true_eq,← Finset.sum_filter] at hc
    simpa using hc
  have hs := Finset.single_le_sum (s := Finset.univ) (f := fun c =>
    if Odd (H ∩ pointColumn partitionCols c).card then (1:ℝ) else 0)
      (fun a _ => by
        by_cases hA : Odd (H ∩ pointColumn partitionCols a).card <;> simp [hA]) (Finset.mem_univ c)
  simpa [hc'] using hs

theorem partition_attains (hne : (Finset.univ : Finset V).Nonempty)
    (hc : cutConnected G Finset.univ Finset.univ) :
    (∀ c, minimal L (partitionCols (V:=V) c)) ∧
    (∀ p : V × Fin 4, (∑ c : Option V, if p ∈ pointColumn partitionCols c then (1:ℝ) else 0)=1) ∧
    (∀ H : Finset (V × Fin 4), Odd H.card →
      1 ≤ ∑ c : Option V, (if Odd (H ∩ pointColumn partitionCols c).card then (1:ℝ) else 0)) ∧
    ((∑ c : Option V, (1:ℝ))=(Fintype.card V:ℝ)+1) := by
  refine ⟨?_,degreePartition,oddPartition,?_⟩
  · intro c
    cases c with
    | none => exact allStars_minimal L hne hc
    | some v => exact singleTrio_minimal L v
  · simp

end TIR2.Amigo05.V70
