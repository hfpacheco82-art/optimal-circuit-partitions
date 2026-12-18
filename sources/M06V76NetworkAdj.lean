import M06V76Network
import M06V76Branch

open TIR2.V57.Geometry TIR2.Amigo04.Topology M05.Core
namespace M06V76

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def adjacent (G : Network V E) (x y : V) : Prop :=
  x ≠ y ∧ ∃ e, G.ends e = {x,y}

instance (G : Network V E) : DecidableRel (adjacent G) := fun x y => by
  unfold adjacent
  infer_instance

theorem adjacent_symm (G : Network V E) : Symmetric (adjacent G) := by
  rintro x y ⟨h,e,he⟩
  exact ⟨h.symm,e,he.trans (Finset.pair_comm _ _)⟩

theorem adjacency_projection (G : Network V E) (src dst : E → V)
    (ends : ∀ e, src e ≠ dst e ∧ G.ends e = {src e,dst e})
    (F : Finset E) (v : V) :
    (F ∩ ports G v).card =
      (Finset.univ.filter (fun w => ∃ e ∈ F, G.ends e = {v,w} ∧ v ≠ w)).card := by
  classical
  let other (e : E) := if src e = v then dst e else src e
  have pair (e : E) (he : e ∈ ports G v) :
      G.ends e = {v,other e} ∧ v ≠ other e := by
    have hv := (mem_ports G v e).mp he
    rw [(ends e).2,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with hh | hh
    · have hs : src e = v := hh.symm
      have hne : v ≠ dst e := fun h => (ends e).1 (hs.trans h)
      refine ⟨?_,?_⟩
      · rw [show other e = dst e by simp [other,hs], (ends e).2, hs]
      · simpa only [other,if_pos hs] using hne
    · have hne : src e ≠ v := fun h => (ends e).1 (h.trans hh)
      have hd : dst e = v := hh.symm
      refine ⟨?_,?_⟩
      · rw [show other e = src e by simp [other,hne],(ends e).2,hd,Finset.pair_comm]
      · simpa only [other,if_neg hne] using hne.symm
  have himg : (F ∩ ports G v).image other =
      Finset.univ.filter (fun w => ∃ e ∈ F, G.ends e = {v,w} ∧ v ≠ w) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨e,⟨he,hp⟩,rfl⟩
      exact ⟨e,he,pair e hp⟩
    · rintro ⟨e,he,he',hne⟩
      have hp := (mem_ports G v e).mpr (by simp [he'])
      refine ⟨e,⟨he,hp⟩,?_⟩
      have h := (pair e hp).1.symm.trans he'
      have hmem : other e ∈ ({v,w}:Finset V) := by rw [← h]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      exact hmem.resolve_left (pair e hp).2.symm
  rw [← himg,Finset.card_image_of_injOn]
  intro a ha b hb eq
  have ha' := (Finset.mem_inter.mp ha).2
  have hb' := (Finset.mem_inter.mp hb).2
  apply G.simple
  rw [(pair a ha').1,(pair b hb').1,eq]

theorem adjacent_cubic (G : Network V E) (v : V) :
    (neighbors (adjacent G) v).card = 3 := by
  obtain ⟨src,dst,h⟩ := endpoints_of_network G
  have hh := adjacency_projection G src dst h Finset.univ v
  rw [Finset.univ_inter, show (ports G v).card=3 from G.cubic v] at hh
  have heq : neighbors (adjacent G) v =
    Finset.univ.filter (fun w => ∃ e ∈ (Finset.univ : Finset E), G.ends e = {v,w} ∧ v ≠ w) := by
    ext w
    simp only [neighbors,adjacent,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [heq, ← hh]

theorem adjacent_reachable (G : Network V E)
    (conn : cutConnected G Finset.univ Finset.univ) :
    ∀ i j, Relation.ReflTransGen (adjacent G) i j := by
  obtain ⟨src,dst,h⟩ := endpoints_of_network G
  intro i j
  induction reach_of_cuts G src dst (fun e => (h e).2) conn i j with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨e,he|he⟩ := hab
    · obtain ⟨rfl,rfl⟩ := he
      exact ih.tail ⟨(h e).1,e,(h e).2⟩
    · obtain ⟨rfl,rfl⟩ := he
      exact ih.tail (adjacent_symm G ⟨(h e).1,e,(h e).2⟩)

theorem subdegree_neighbors (G : Network V E) (S : Finset V) {v : V} (hv : v ∈ S) :
    subdegree G (inside G S) v = (S.filter (adjacent G v)).card := by
  obtain ⟨src,dst,h⟩ := endpoints_of_network G
  unfold subdegree
  rw [adjacency_projection G src dst h]
  congr 1
  ext w
  simp only [adjacent,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨e,he,he',hn⟩
    exact ⟨(mem_inside_iff_endpoints G).mp he (by simp [he']), hn,e,he'⟩
  · rintro ⟨hw,hn,e,he⟩
    refine ⟨e,(mem_inside_iff_endpoints G).mpr ?_,he,hn⟩
    rw [he]
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hv,hw]

#print axioms adjacent_symm
#print axioms adjacency_projection
#print axioms adjacent_cubic
#print axioms adjacent_reachable
#print axioms subdegree_neighbors
end M06V76
