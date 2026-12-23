import FiveSortedSrcComplete
set_option autoImplicit false

namespace ShanRankNineArithmetic.B51Geometry.FourSix
open MaskClause
/-- No candidate anchor in the canonical residual five-triple incidence geometry.
    No assumed sorted row order, externally fixed blocks, or trusted computation. -/
theorem canonical_five_excluded (rows : List (List Nat)) : ¬ AnchorSpec [13,22,42,49,67] rows := by
  intro h
  have h0 : ([13,22,42,49,67] : List Nat).countP (fun b=>b.testBit 7)=0 := by decide
  obtain ⟨ss,_,hs,hord⟩ := sortAnchors h (i:=7) (by decide) h0
  exact FiveSorted.noCtx ⟨hs,FiveSorted.actualCovers hs,
    by decide,h0,hord,by simp [FiveSorted.pins]⟩

/-- Original four packed disjoint stars cannot leave exactly five degree-three
    points in the exceptional residual. No geometric or computational premise. -/
theorem physical_five_excluded {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) {Q : List Nat} (hQ : B50Common.QuadPacking H Q)
    (hQ4 : Q.length=4) :
    degreeCountOn (LoFaroGeometry.clear H Q) (LoFaroGeometry.clear H Q).vertices 3≠5 := by
  apply exclude_456_of_canonical_anchor_exclusion hH ht hm hd hQ hQ4 (by decide)
  intro canon hc rows
  have hj : canon = [13,22,42,49,67] := by simpa [canonicalModels] using hc
  subst canon
  exact canonical_five_excluded rows
#print canonical_five_excluded
#print physical_five_excluded
#print axioms canonical_five_excluded
#print axioms physical_five_excluded
end ShanRankNineArithmetic.B51Geometry.FourSix

