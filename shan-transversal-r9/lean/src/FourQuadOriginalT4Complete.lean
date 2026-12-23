import FourPaschPhysical
import B51FourPencilExcluded
import FourOneFinal
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourOriginal
open LoFaroGeometry B50Common FourSix

/-- All original four-star packings are excluded when clearing four packed
    stars leaves exactly four degree-three vertices. No numerical premise. -/
theorem physical_four_excluded {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) :
    degreeCountOn (clear H Q) (clear H Q).vertices 3≠4 := by
  intro h4
  obtain ⟨_,_,c,hc,_,_,_,hs⟩ :=
    FourSix.MaskClause.FourPasch.t4_only_pencil_or_one hH ht hm hd hQ hQ4 h4
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact MaskClause.pencil_excluded _ hs
  · exact MaskClause.FourOne.four_one_canonical_excluded hs

#check physical_four_excluded
#print axioms physical_four_excluded
end ShanRankNineArithmetic.B51Geometry.FourOriginal
