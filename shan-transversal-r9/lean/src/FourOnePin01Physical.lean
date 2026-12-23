import FourOnePin01G900
import FourOnePin01Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin01Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : False :=
  FourOnePin01.noModel (FourOnePin01Prefix947 h hs)
#print FourOnePin01Pins
#print axioms FourOnePin01Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
