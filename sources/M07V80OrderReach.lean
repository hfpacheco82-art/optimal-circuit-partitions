import M07V80OrderCuts

open TIR2.V57.Geometry TIR2.Amigo04.Topology
namespace TIR2.V80
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E)

/-- The graph induced by the vertices outside a finite block, on the literal
endpoints of the original cubic graph. -/
def outsideAdj (D : Finset V) (a b : {v : V // v ∉ D}) : Prop :=
  a.val ≠ b.val ∧ ∃ e, G.ends e = {a.val,b.val}

abbrev OutsideReach (D : Finset V) :=
  Relation.ReflTransGen (outsideAdj G D)

theorem outside_preconnected (h3 : Cut3 G) (D : Finset V)
    (hD : (cut G D).card < 6) : ∀ a b, OutsideReach G D a b := by
  classical
  intro a b
  by_contra hb
  let S : Finset V := Finset.univ.filter fun v =>
    ∃ c : {w : V // w ∉ D}, c.val = v ∧ OutsideReach G D a c
  let T : Finset V := (Finset.univ \ D) \ S
  have haS : a.val ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨a,rfl,Relation.ReflTransGen.refl⟩
  have hbNS : b.val ∉ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    rintro ⟨c,hc,hr⟩
    exact hb ((Subtype.ext hc : c = b) ▸ hr)
  have hSD : Disjoint S D := by
    apply Finset.disjoint_left.mpr
    intro v hv
    have hh : ∃ c : {w : V // w ∉ D}, c.val = v ∧ OutsideReach G D a c := by
      simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using hv
    rcases hh with ⟨c,hc,_⟩
    exact hc ▸ c.property
  have hTD : Disjoint T D := by
    apply Finset.disjoint_left.mpr
    intro v hv
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
  have hST : Disjoint S T := by
    exact Finset.disjoint_left.mpr fun _ hv ht => (Finset.mem_sdiff.mp ht).2 hv
  have hcover (v : V) : v ∈ S ∨ v ∈ T ∨ v ∈ D := by by_cases hs : v ∈ S <;> simp [hs,T]; tauto
  have hbT : b.val ∈ T := by simpa [T,hbNS] using b.property
  obtain ⟨e,x,y,hx,hy,he⟩ := cut_after_delete G h3 D S T hSD hTD hST
    hcover ⟨a.val,haS⟩ ⟨b.val,hbT⟩ hD
  have hh : ∃ c : {w : V // w ∉ D}, c.val = x ∧ OutsideReach G D a c := by
    simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using hx
  obtain ⟨c,rfl,hc⟩ := hh
  let d : {w : V // w ∉ D} := ⟨y,Finset.disjoint_left.mp hTD hy⟩
  have hxy : c.val ≠ y := fun h => Finset.disjoint_left.mp hST (h ▸ hx) hy
  have hed : outsideAdj G D c d := ⟨hxy,e,he⟩
  have hyS : y ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨d,rfl,hc.tail hed⟩
  exact Finset.disjoint_left.mp hST hyS hy

theorem terminal_outside_preconnected (h3 : Cut3 G) {u t : V} (hne : u ≠ t)
    {e : E} (he : G.ends e = {u,t}) : ∀ a b, OutsideReach G {u,t} a b :=
  outside_preconnected G h3 _ (by have := terminal_cut_card G hne he; omega)

theorem one_outside_preconnected (h3 : Cut3 G) (u : V) :
    ∀ a b, OutsideReach G {u} a b :=
  outside_preconnected G h3 _ (by have := single_cut_card G u; omega)

#print axioms terminal_outside_preconnected
#print axioms one_outside_preconnected
end TIR2.V80
