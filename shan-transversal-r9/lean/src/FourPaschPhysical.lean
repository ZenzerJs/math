import FourPaschEight
import FourPaschTransport
import FQOrbitPaschComplete
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch

theorem keys_to_pins : FQOrbitPasch.reps.all (fun r=>eight.contains (keyUnits r))=true := by decide +kernel
theorem pasch4_excluded {rs : List (List Nat)} (h : AnchorSpec [7,25,42,52] rs) : False := by
  obtain ⟨r,hr,ss,hss,_hsort,hpin⟩ := FQOrbitPasch.normalized h
  exact eight_pinned_excluded hss (List.contains_iff_mem.mp (List.all_eq_true.mp keys_to_pins r hr)) hpin
#print axioms pasch4_excluded
open B50Common LoFaroGeometry in
/-- In an actual four-star packing with exactly 4 residual degree-three
    vertices, their masks must now have a common line on at least 3 triples:
    either four concurrent, or three concurrent and an exterior fourth. -/
theorem t4_only_pencil_or_one {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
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
  · subst c; exact False.elim (pasch4_excluded hs)
#print axioms t4_only_pencil_or_one
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
