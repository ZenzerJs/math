import FourOnePin05G1080
import FourOnePin05Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin05Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : False :=
  FourOnePin05.noModel (FourOnePin05Prefix1238 h hs)
#print FourOnePin05Pins
#print axioms FourOnePin05Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
