import FourPaschMaskBase
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
open B50Common LoFaroGeometry in
/-- In an actual four-star packing with exactly 4 residual degree-three
    vertices, their masks must now have a common line on at least 3 triples:
    either four concurrent, or three concurrent and an exterior fourth. -/
theorem t4_reduces_of_pasch_excluded (noPasch : ∀ {rs}, ¬AnchorSpec [7,25,42,52] rs) {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h4 : degreeCountOn (clear H Q) (clear H Q).vertices 3=4) :
    let K:=clear H Q
    ∃ V : List (List Nat), V.Perm K.edges ∧ ∃ c∈([[7,25,97,385],[14,19,37,73]] : List (List Nat)),
       (physicalMaskList K V).Perm c ∧ ∃ a∈Q,AnchorSpec c ((H.star a).map (traceRow K V)) := by
  obtain ⟨V,hV,c,hc,hp,a,ha,hs⟩ := anchor_456_physical hH ht hm hd hQ hQ4 h4 (Or.inl rfl)
  have hc' : c=[7,25,97,385] ∨ c=[14,19,37,73] ∨ c=[7,25,42,52] := by
    simpa [canonicalModels] using hc
  refine ⟨V,hV,c,?_,hp,a,ha,hs⟩
  rcases hc' with e|e|e
  · simp [e]
  · simp [e]
  · subst c; exact False.elim (noPasch hs)
#print axioms t4_reduces_of_pasch_excluded
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
