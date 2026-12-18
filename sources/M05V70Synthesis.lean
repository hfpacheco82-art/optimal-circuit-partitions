import M05V70Geometry
import M05V70LP
open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.Amigo05.V70

/-- Canonical cheapest realization of each flag pattern. -/
def buildMask : Bool → Bool → Bool → Mask
  | false,false,false => zeroMask
  | true,false,false => (true,false,false,true)
  | false,true,false => (false,true,false,true)
  | false,false,true => (false,false,true,true)
  | false,true,true => (true,false,false,false)
  | true,false,true => (false,true,false,false)
  | true,true,false => (false,false,true,false)
  | true,true,true => starMask

theorem buildFlags (a b c : Bool) : flags (buildMask a b c) = (a,b,c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem buildCheap (a b c : Bool) : lowMask (buildMask a b c) = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem buildMinimal_local (a b c : Bool) (h : 2 ≤ a.toNat+b.toNat+c.toNat)
    (n : Mask) (hn : subMask n (buildMask a b c)) :
    n = zeroMask ∨ n = buildMask a b c := by
  obtain ⟨p,q,u,w⟩ := n
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases u <;> cases w <;>
    simp_all [buildMask,subMask,zeroMask,starMask]

theorem zeroMask_sub (m : Mask) : subMask zeroMask m := by simp [subMask,zeroMask]
theorem sub_zero_eq (m : Mask) (hm : subMask m zeroMask) : m = zeroMask := by
  obtain ⟨a,b,c,u⟩ := m
  cases a <;> cases b <;> cases c <;> cases u <;> simp_all [subMask,zeroMask]

theorem sub_reflexive (m : Mask) : subMask m m := by simp [subMask]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Network V E} (L : Labelling G)

def synthesis (F : Finset E) (v : V) : Mask :=
  buildMask (decide (L.port v 0 ∈ F)) (decide (L.port v 1 ∈ F)) (decide (L.port v 2 ∈ F))

theorem synthesis_active (F : Finset E) (v : V) :
    localActive L (synthesis L F) v = F ∩ ports G v := by
  have H (i : Fin 3) : flagAt (synthesis L F v) i = decide (L.port v i ∈ F) := by
    fin_cases i <;> simp [flagAt,synthesis,buildFlags]
  rw [← L.onboard v]
  ext e
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
    simp [H] at hi
    exact Finset.mem_inter.mpr ⟨hi,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  · intro hm
    obtain ⟨he,hp⟩ := Finset.mem_inter.mp hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨i,by simp [H,he],rfl⟩

theorem synthesis_coherent (F : Finset E) : coherent L (synthesis L F) := by
  intro e u hu v hv
  rw [synthesis_active L F u,synthesis_active L F v]
  simp [mem_ports,hu,hv]

theorem synthesis_degree (F : Finset E) (v : V) :
    t (synthesis L F v) = subdegree G F v := by
  rw [← local_active_card L (synthesis L F) v,synthesis_active L F v,subdegree]

theorem synthesis_off (F : Finset E) (S : Finset V) (hF : F ⊆ inside G S)
    (v : V) (hv : v ∉ S) : synthesis L F v = zeroMask := by
  have ha (i : Fin 3) : L.port v i ∉ F := by
    intro he
    have H : L.port v i ∈ ports G v := by
      rw [← L.onboard]; exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact hv ((mem_inside_iff_endpoints G).mp (hF he) ((mem_ports G v _).mp H))
  simp [synthesis,ha,buildMask]

theorem synthesis_minimal (S : Finset V) (F : Finset E) (hf : F ⊆ inside G S)
    (hne : S.Nonempty) (hconn : cutConnected G S F) (hmin : ∀ v ∈ S, 2 ≤ subdegree G F v) :
    minimal L (synthesis L F) := by
  classical
  refine ⟨synthesis_coherent L F, ?_, ?_⟩
  · obtain ⟨u,hu⟩ := hne
    refine ⟨u,t_positive_nonzero _ ?_⟩
    rw [synthesis_degree]
    have := hmin u hu
    omega
  · intro m hm hc hmne
    let U := S.filter (fun v => m v ≠ zeroMask)
    have hU : U ⊆ S := Finset.filter_subset _ _
    have ho (v : V) (hv : v ∉ S) : m v = zeroMask := by
      have hh := hm v
      rw [synthesis_off L F S hf v hv] at hh
      exact sub_zero_eq _ hh
    have HH (v : V) (hv : v ∈ S) : m v = zeroMask ∨ m v = synthesis L F v := by
      have hx := hmin v hv
      rw [← synthesis_degree L F v] at hx
      simp only [synthesis,t,buildFlags] at hx
      exact buildMinimal_local _ _ _ hx (m v) (hm v)
    have hUne : U.Nonempty := by
      obtain ⟨v,hv⟩ := hmne
      refine ⟨v,Finset.mem_filter.mpr ⟨?_,hv⟩⟩
      by_contra hn
      exact hv (ho v hn)
    have hUs : U = S := by
      by_cases hn : U = S
      · exact hn
      exfalso
      obtain ⟨e,he,hcross⟩ := hconn U hU hUne hn
      obtain ⟨u,v,huv,hend⟩ := Finset.card_eq_two.mp (G.loopless e)
      obtain ⟨u,v,huv,hend,hu,hv⟩ :
          ∃ u v, u ≠ v ∧ G.ends e = {u,v} ∧ u ∈ U ∧ v ∉ U := by
        have hcross' : (U ∩ ({u,v} : Finset V)).card = 1 := by rwa [hend] at hcross
        by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
        · have hcont : ({u,v} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,hu,hv]
          rw [Finset.inter_eq_right.mpr hcont,Finset.card_pair huv] at hcross'
          omega
        · exact ⟨u,v,huv,hend,hu,hv⟩
        · exact ⟨v,u,huv.symm,by simpa [Finset.pair_comm] using hend,hv,hu⟩
        · have C : U ∩ ({u,v} : Finset V) = ∅ := by
            ext x
            simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,
              Finset.not_mem_empty,iff_false]
            rintro ⟨hx,rfl|rfl⟩ <;> contradiction
          simp [C] at hcross'
      have hue : u ∈ G.ends e := by simp [hend]
      have hve : v ∈ G.ends e := by simp [hend]
      have hvS := (mem_inside_iff_endpoints G).mp (hf he) hve
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' : m v = zeroMask := by
        by_contra hn
        exact hv (Finset.mem_filter.mpr ⟨hvS,hn⟩)
      have hs := (HH u (hU hu)).resolve_left hu'
      have hae : e ∈ localActive L m u := by
        have h₀ : localActive L m u = localActive L (synthesis L F) u := by simp [localActive,hs]
        rw [h₀,synthesis_active]
        exact Finset.mem_inter.mpr ⟨he,(mem_ports G u e).mpr hue⟩
      have hbe : e ∈ localActive L m v := (hc e u hue v hve).mp hae
      have hv₀ : localActive L m v = localActive L (fun _ => zeroMask) v := by simp [localActive,hv']
      rw [hv₀,local_active_zero] at hbe
      exact Finset.not_mem_empty e hbe
    funext v
    by_cases hv : v∈S
    · have hU' : v∈U := by rw [hUs]; exact hv
      exact (HH v hv).resolve_left (Finset.mem_filter.mp hU').2
    · rw [ho v hv,synthesis_off L F S hf v hv]

end TIR2.Amigo05.V70
