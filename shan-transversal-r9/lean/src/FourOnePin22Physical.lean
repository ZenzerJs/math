import FourOnePin22G900
import FourOnePin22Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin22Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : False :=
  FourOnePin22.noModel (FourOnePin22Prefix1017 h hs)
#print FourOnePin22Pins
#print axioms FourOnePin22Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
