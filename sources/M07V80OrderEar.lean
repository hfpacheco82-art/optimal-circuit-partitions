import M07V80OrderReach

open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

def Adjacent (a b : V) : Prop := a ≠ b ∧ ∃ e, G.ends e = {a,b}

theorem adjacent_symm {a b : V} (h : Adjacent G a b) : Adjacent G b a :=
  ⟨h.1.symm,h.2.imp fun _ he => by rwa [Finset.pair_comm]⟩

theorem reach_through_induced_edge (K : Finset V) {a b c : {v : V // v ∉ K}}
    (h : OutsideReach G K a b) (e : Adjacent G b c) : OutsideReach G K a c :=
  h.tail e

/-- Two distinct attachment vertices of an outside component. Crucially, one
attachment differs from both terminal vertices, so an ear can be inserted
without separating the terminal pair. -/
theorem ear_contacts_of_proper (h3 : Cut3 G) (K : Finset V)
    {s u t : V} (hsK : s ∈ K) (huK : u ∈ K) (htK : t ∈ K)
    (hsu : s ≠ u) (hst : s ≠ t) (hut : u ≠ t)
    {e : E} (he : G.ends e = {u,t}) (z : {v : V // v ∉ K}) :
    ∃ (p q : V) (x y : {v : V // v ∉ K}), p ∈ K ∧ q ∈ K ∧ p ≠ q ∧ p ≠ u ∧ p ≠ t ∧
      Adjacent G x p ∧ Adjacent G y q ∧ OutsideReach G K z x ∧ OutsideReach G K z y := by
  classical
  let C : Finset V := Finset.univ.filter fun v =>
    ∃ c : {w : V // w ∉ K}, c.val = v ∧ OutsideReach G K z c
  have hc_spec (v : V) : v ∈ C ↔
      ∃ c : {w : V // w ∉ K}, c.val = v ∧ OutsideReach G K z c := by simp [C]
  have hcK : Disjoint C K := by
    apply Finset.disjoint_left.mpr
    intro v hv
    obtain ⟨c,rfl,_⟩ := (hc_spec _).mp hv
    exact c.property
  have hc : C.Nonempty :=
    ⟨z.val,(hc_spec _).mpr ⟨z,rfl,Relation.ReflTransGen.refl⟩⟩
  have contact (D : Finset V) (hDK : D ⊆ K) (hD : (cut G D).card < 6)
      (w : V) (hwK : w ∈ K) (hwD : w ∉ D) :
      ∃ (p : V) (x : {v : V // v ∉ K}), p ∈ K ∧ p ∉ D ∧
        Adjacent G x p ∧ OutsideReach G K z x := by
    let T : Finset V := (Finset.univ \ D) \ C
    have hcD := Finset.disjoint_right.mpr
      fun _ hv hc => Finset.disjoint_left.mp hcK hc (hDK hv)
    have hTD : Disjoint T D := Finset.disjoint_left.mpr
      fun _ hv => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
    have hcT : Disjoint C T := Finset.disjoint_left.mpr
      fun _ hv ht => (Finset.mem_sdiff.mp ht).2 hv
    have hcov (v : V) : v ∈ C ∨ v ∈ T ∨ v ∈ D := by
      by_cases h : v ∈ C <;> simp [h,T]
      tauto
    have hwC : w ∉ C := fun hw => Finset.disjoint_left.mp hcK hw hwK
    have hwT : w ∈ T := by simp [T,hwD,hwC]
    obtain ⟨j,a,p,ha,hp,hj⟩ := cut_after_delete G h3 D C T hcD hTD hcT hcov hc ⟨w,hwT⟩ hD
    obtain ⟨x,rfl,hx⟩ := (hc_spec _).mp ha
    have hxnp : x.val ≠ p := fun h => Finset.disjoint_left.mp hcT (h ▸ ha) hp
    have hadj : Adjacent G x p := ⟨hxnp,j,hj⟩
    refine ⟨p,x,?_,Finset.disjoint_left.mp hTD hp,hadj,hx⟩
    by_contra! hpK
    let y : {v : V // v ∉ K} := ⟨p,hpK⟩
    have hy : p ∈ C := (hc_spec _).mpr ⟨y,rfl,reach_through_induced_edge G K hx hadj⟩
    exact Finset.disjoint_left.mp hcT hy hp
  obtain ⟨p,x,hpK,hpD,hxp,hx⟩ := contact {u,t}
    (Finset.insert_subset_iff.mpr ⟨huK,Finset.singleton_subset_iff.mpr htK⟩)
    (by have := terminal_cut_card G hut he; omega)
    s hsK (by simp [hsu,hst])
  have hpu : p ≠ u := fun h => hpD (by simp [h])
  have hpt : p ≠ t := fun h => hpD (by simp [h])
  obtain ⟨q,y,hqK,hqP,hyq,hy⟩ := contact {p}
    (Finset.singleton_subset_iff.mpr hpK)
    (by have := single_cut_card G p; omega) t htK (by simpa [eq_comm] using hpt)
  exact ⟨p,q,x,y,hpK,hqK,fun h => hqP (by simp [h]),hpu,hpt,hxp,hyq,hx,hy⟩

#print axioms ear_contacts_of_proper
end TIR2.V80
