import FourOnePin25G900
import FourOnePin25Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin25Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : False :=
  FourOnePin25.noModel (FourOnePin25Prefix1060 h hs)
#print FourOnePin25Pins
#print axioms FourOnePin25Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
