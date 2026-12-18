import M07V81TriangleLocal
import M05V70Synthesis

namespace TIR2.V81.Triangle
open TIR2.V57.Geometry TIR2.Amigo05.V70
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : Network V E} (L : Labelling H)

abbrev TrVertex (V : Type*) := V × Fin 3
-- Internal edges are indexed by their omitted port.
abbrev TrEdge (V E : Type*) := (V × Fin 3) ⊕ E

def inVertex (v : V) : Fin 3 ↪ TrVertex V :=
  ⟨fun j => (v,j), fun _ _ h => congrArg Prod.snd h⟩

theorem port_exists (e : E) {v : V} (hv : v ∈ H.ends e) :
    ∃ j, L.port v j = e := by
  have h := (mem_ports H v e).2 hv
  rw [← L.onboard] at h
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
  exact ⟨j,hj⟩

def extIndex (v : V) (e : E) : Fin 3 :=
  if h : v ∈ H.ends e then Classical.choose (port_exists L e h) else 0

theorem extIndex_spec (v : V) (e : E) (hv : v ∈ H.ends e) :
    L.port v (extIndex L v e) = e := by
  rw [extIndex,dif_pos hv]
  exact Classical.choose_spec (port_exists L e hv)

def outVertex (e : E) : V ↪ TrVertex V :=
  ⟨fun v => (v, extIndex L v e), fun _ _ h => congrArg Prod.fst h⟩

def trEnds : TrEdge V E → Finset (TrVertex V)
  | Sum.inl (v,p) => (Finset.univ.erase p).map (inVertex v)
  | Sum.inr e => (H.ends e).map (outVertex L e)

theorem trEnds_loopless (x : TrEdge V E) : (trEnds L x).card = 2 := by
  rcases x with ⟨v,p⟩|e
  · simp [trEnds, Finset.card_erase_of_mem (Finset.mem_univ p)]
  · simp [trEnds,H.loopless]

theorem in_trEnds_internal (w v : V) (j p : Fin 3) :
    (w,j) ∈ trEnds L (Sum.inl (v,p)) ↔ w = v ∧ j ≠ p := by
  change (w,j) ∈ (Finset.univ.erase p).map (inVertex v) ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    change (v,i) = (w,j) at he
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    exact ⟨rfl,(Finset.mem_erase.mp hi).1⟩
  · rintro ⟨rfl,hjp⟩
    exact ⟨j,by simp [hjp],rfl⟩

theorem in_trEnds_external (v : V) (j : Fin 3) (e : E) :
    (v,j) ∈ trEnds L (Sum.inr e) ↔ L.port v j = e := by
  change (v,j) ∈ (H.ends e).map (outVertex L e) ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, hw, hEq⟩
    change (w,extIndex L w e) = (v,j) at hEq
    rcases Prod.mk.inj hEq with ⟨rfl,hj⟩
    rw [← hj, extIndex_spec _ _ _ hw]
  · intro hj
    have hc : e ∈ (Finset.univ.map (L.port v)) :=
      Finset.mem_map.mpr ⟨j,Finset.mem_univ j,hj⟩
    rw [L.onboard,mem_ports] at hc
    exact ⟨v,hc,Prod.ext rfl ((L.port v).injective ((extIndex_spec _ _ _ hc).trans hj.symm))⟩

theorem trEnds_simple : Function.Injective (trEnds L) := by
  rintro (⟨v,p⟩|e) (⟨w,q⟩|f) h
  · have hh (j : Fin 3) (hj : j ≠ p) : v=w ∧ j ≠ q := by
      exact (in_trEnds_internal L v w j q).1 (h ▸
        (in_trEnds_internal L v v j p).2 ⟨rfl,hj⟩)
    have hne : ∃ j : Fin 3, j ≠ p := by fin_cases p <;> decide
    obtain ⟨j,hj⟩ := hne
    obtain ⟨rfl,_⟩ := hh j hj
    by_cases hqp : q = p
    · simp [hqp]
    · exact ((hh q hqp).2 rfl).elim
  · exfalso
    obtain ⟨u,z,huz,hends⟩ := Finset.card_eq_two.mp (H.loopless f)
    have hu : (u, extIndex L u f) ∈ trEnds L (Sum.inr f) := by
      rw [in_trEnds_external,extIndex_spec _ _ _ (by simp [hends])]
    have hz : (z, extIndex L z f) ∈ trEnds L (Sum.inr f) := by
      rw [in_trEnds_external,extIndex_spec _ _ _ (by simp [hends])]
    exact huz (((in_trEnds_internal L u v _ _).1 (h.symm ▸ hu)).1.trans
      ((in_trEnds_internal L z v _ _).1 (h.symm ▸ hz)).1.symm)
  · exfalso
    obtain ⟨u,z,huz,hends⟩ := Finset.card_eq_two.mp (H.loopless e)
    have hu : (u, extIndex L u e) ∈ trEnds L (Sum.inr e) := by
      rw [in_trEnds_external,extIndex_spec _ _ _ (by simp [hends])]
    have hz : (z, extIndex L z e) ∈ trEnds L (Sum.inr e) := by
      rw [in_trEnds_external,extIndex_spec _ _ _ (by simp [hends])]
    exact huz (((in_trEnds_internal L u w _ _).1 (h ▸ hu)).1.trans
      ((in_trEnds_internal L z w _ _).1 (h ▸ hz)).1.symm)
  · apply congrArg Sum.inr
    apply H.simple
    have im (g : E) : (trEnds L (Sum.inr g)).image Prod.fst = H.ends g := by
      ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u,hu,rfl⟩
        obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hu
        exact hw
      · intro hz
        exact ⟨(z,extIndex L z g),Finset.mem_map.mpr ⟨z,hz,rfl⟩,rfl⟩
    rw [← im e,← im f,h]

def inEdge (v : V) : Fin 3 ↪ TrEdge V E :=
  ⟨fun j => Sum.inl (v,j), fun _ _ h => by injection h with h'; exact congrArg Prod.snd h'⟩

theorem trPorts (v : V) (j : Fin 3) :
    Finset.univ.filter (fun x : TrEdge V E => (v,j) ∈ trEnds L x) =
      insert (Sum.inr (L.port v j)) ((Finset.univ.erase j).map (inEdge v)) := by
  ext x
  rcases x with ⟨w,p⟩|e
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,in_trEnds_internal,
         Finset.mem_insert,Sum.inl_ne_inr,false_or,Finset.mem_map]
    constructor
    · rintro ⟨rfl,hjp⟩
      exact ⟨p,by simp [Ne.symm hjp],rfl⟩
    · rintro ⟨i,hi,he⟩
      change Sum.inl (v,i) = Sum.inl (w,p) at he
      rcases Prod.mk.inj (Sum.inl.inj he) with ⟨rfl,rfl⟩
      exact ⟨rfl,Ne.symm (Finset.mem_erase.mp hi).1⟩
  · simp [in_trEnds_external,inEdge,Finset.mem_map,eq_comm (a:=e)]

theorem trEnds_cubic (u : TrVertex V) :
    (Finset.univ.filter (fun x : TrEdge V E => u ∈ trEnds L x)).card = 3 := by
  rcases u with ⟨v,j⟩
  rw [trPorts]
  rw [Finset.card_insert_of_not_mem]
  · simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  · simp [inEdge, Finset.mem_map]

def Tr : Network (TrVertex V) (TrEdge V E) :=
  ⟨trEnds L,trEnds_loopless L,trEnds_simple L,trEnds_cubic L⟩

theorem trVert_count : Fintype.card (TrVertex V) = 3 * Fintype.card V := by
  simp [TrVertex, Nat.mul_comm]

-- For ports 0,1,2, order the other endpoints increasingly.
def leftOmit (j : Fin 3) : Fin 3 :=
  if j = 2 then 1 else 2

def rightOmit (j : Fin 3) : Fin 3 :=
  if j = 0 then 1 else 0

def trPortFun (u : TrVertex V) (q : Fin 3) : TrEdge V E :=
  if q = 0 then Sum.inr (L.port u.1 u.2)
  else if q = 1 then Sum.inl (u.1,leftOmit u.2)
  else Sum.inl (u.1,rightOmit u.2)

theorem trPort_injective (u : TrVertex V) : Function.Injective (trPortFun L u) := by
  intro i j h
  rcases u with ⟨v,p⟩
  fin_cases p <;> fin_cases i <;> fin_cases j <;> simp_all [trPortFun,leftOmit,rightOmit]

def trLabel : Labelling (Tr L) := by
  refine ⟨fun u => ⟨trPortFun L u,trPort_injective L u⟩,?_⟩
  rintro ⟨v,j⟩
  change _ = Finset.univ.filter (fun x : TrEdge V E => (v,j) ∈ trEnds L x)
  rw [trPorts]
  ext x
  rcases x with ⟨w,p⟩|e <;> simp only [Finset.mem_map,Finset.mem_univ,true_and,
     Function.Embedding.coeFn_mk,Finset.mem_insert]
  · constructor
    · rintro ⟨i,hi⟩
      right
      fin_cases i <;> simp [trPortFun] at hi
      · exact ⟨leftOmit j, by fin_cases j <;> decide, congrArg Sum.inl (Prod.ext hi.1 hi.2)⟩
      · exact ⟨rightOmit j, by fin_cases j <;> decide, congrArg Sum.inl (Prod.ext hi.1 hi.2)⟩
    · rintro (hh|⟨i,hi,he⟩)
      · cases hh
      · have hv : i ≠ j := (Finset.mem_erase.mp hi).1
        have hI : i=leftOmit j ∨ i=rightOmit j := by
          fin_cases i <;> fin_cases j <;> simp_all [leftOmit,rightOmit]
        rcases hI with rfl|rfl
        · exact ⟨1,by simpa [trPortFun,inEdge] using he⟩
        · exact ⟨2,by simpa [trPortFun,inEdge] using he⟩
  · constructor
    · rintro ⟨i,hi⟩
      fin_cases i <;> simp_all [trPortFun]
    · rintro (hh|⟨i,hi,he⟩)
      · exact ⟨0,by simpa [trPortFun] using hh.symm⟩
      · cases he

#print axioms Tr
#print axioms trLabel
#print axioms trVert_count

end
end TIR2.V81.Triangle
