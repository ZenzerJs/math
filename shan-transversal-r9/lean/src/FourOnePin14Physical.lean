import FourOnePin14G900
import FourOnePin14Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin14Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : False :=
  FourOnePin14.noModel (FourOnePin14Prefix1018 h hs)
#print FourOnePin14Pins
#print axioms FourOnePin14Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
