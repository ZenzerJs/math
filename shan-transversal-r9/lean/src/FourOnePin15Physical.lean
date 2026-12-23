import FourOnePin15G720
import FourOnePin15Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin15Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : False :=
  FourOnePin15.noModel (FourOnePin15Prefix750 h hs)
#print FourOnePin15Pins
#print axioms FourOnePin15Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
