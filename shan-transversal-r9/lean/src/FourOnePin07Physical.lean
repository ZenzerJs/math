import FourOnePin07G1080
import FourOnePin07Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin07Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : False :=
  FourOnePin07.noModel (FourOnePin07Prefix1148 h hs)
#print FourOnePin07Pins
#print axioms FourOnePin07Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
