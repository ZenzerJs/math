import FourQuadResidual456
import FourQuadOriginalT4Complete
import FourFiveComplete
import FourQuadSixActual
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourOriginal
open LoFaroGeometry B50Common FourSix

/-- Actual four-star packing obstruction. The original exceptional H may be
    inactive and need not have exactly 63 points, as neither property is used. -/
theorem no_four_quad_packing_checked {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) : NoFourQuadPacking H :=
by
  intro Q hQ4 hQ
  obtain h4|h5|h6 := FourResidual.residual_456 hH ht hm hd hQ hQ4
  · exact physical_four_excluded hH ht hm hd hQ hQ4 h4
  · exact physical_five_excluded hH ht hm hd hQ hQ4 h5
  · exact physical_six_excluded hH ht hm hd hQ hQ4 h6

/-- Precisely the second argument slot of the historical two-premise
    coefficient assembly; only the separate dense-matcher input remains. -/
theorem original_four_gate_for_coefficient (H : Hypergraph) (hH : H.Valid)
    (_hA : H.Active) (ht : H.Tau 9) (hm : H.m=26)
    (hd : H.maxDegree=4) (_hn : H.n=63) : NoFourQuadPacking H :=
  no_four_quad_packing_checked hH ht hm hd

/-- The rank-nine last active cell, *conditional on the independent
    Dense14Matcher*, not a rank-nine coefficient theorem. -/
theorem exceptional_cell_of_dense14 (matcher : Dense14Matcher)
    {H : Hypergraph} (hH : H.Valid) (hA : H.Active) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63) : False :=
  eliminate_26_4_63_from_no_four_and_dense14 matcher hH hA ht hm hd hn
    (original_four_gate_for_coefficient H hH hA ht hm hd hn)

#print no_four_quad_packing_checked
#check original_four_gate_for_coefficient
#check exceptional_cell_of_dense14
#print axioms no_four_quad_packing_checked
#print axioms exceptional_cell_of_dense14
end ShanRankNineArithmetic.B51Geometry.FourOriginal
