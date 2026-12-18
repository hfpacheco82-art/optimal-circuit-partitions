import AM13ColourMain
import AM13Reindex

open scoped BigOperators
open TIR2.V57.Geometry TIR2.Amigo04.Topology TIR2.Amigo05.V70 M06.Bridge
open TIR2.CP07.V99 TIR2.CP07.V99.AM11
open TIR2.V87.AM13
open TIR2.V80 TIR2.V88.Separators

namespace TIR2.AM13
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
variable {G : Network V E} (L : Labelling G)

theorem biconn_deleteConnected (bc : Biconn (Adjacent G)) : DeleteConnected G := by
  intro u Q hQ ⟨x,hx⟩ ⟨y,hy,hyQ⟩
  classical
  by_contra hn
  apply hyQ
  apply reach_closed (Adjacent G) (bc u x y (fun h => hQ (h ▸ hx)) hy) hx
  intro a b hab ha
  by_contra hb
  obtain ⟨e,he⟩ := hab.2.2.2
  exact hn ⟨e,a,b,ha,hb,hab.2.1,by simp [he],by simp [he]⟩

/-- Article th:main, with the two-terminal LP maximum proved, not assumed.
No hypothesis that the passage differs. -/
theorem article_no_small_odd (e : E) (s t : V) (st : s ≠ t) (hend : G.ends e = {s,t})
    (bc : Biconn (Adjacent G)) (b : I) (r : Pt V → I) (m : I → V → Mask)
    (own : ∀ i p, p ∈ toPointSet (m i) ↔ r p = i)
    (hm : ∀ i, _root_.M08.V85.Circuit (openSig L e) (toPointSet (m i)))
    (hport : ∀ i, halfAt L s e (m i) = if i = b then 1 else 0)
    (hhalves : ∀ i, halfAt L s e (m i) = halfAt L t e (m i))
    (hcard : Fintype.card I = Fintype.card V + 1) :
    let radius := CP07V98.radius (AM11.V98.fromOwners canonOwn none (canon_surj s))
      (AM11.V98.fromOwners r b (alt_surj r m own (fun i => (hm i).1)))
    radius ≠ 1 ∧ radius ≠ 3 := by
  apply no_radius_one_or_three_structural_two L r m own (biconn_deleteConnected bc) e s t st hend b
    (arbitrary_canonical_open_circuit L e st hend bc) hm hport hhalves
  · simpa using hcard.symm
  · intro z hz hzs hzt
    have H := (arbitrary_labelling_optimum L e st hend bc).1 z hz hzs hzt
    simpa using H

#print axioms biconn_deleteConnected
#print axioms article_no_small_odd
end TIR2.AM13
