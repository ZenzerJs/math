import FourOnePin21G1080
import FourOnePin21Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin21Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : False :=
  FourOnePin21.noModel (FourOnePin21Prefix1179 h hs)
#print FourOnePin21Pins
#print axioms FourOnePin21Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
