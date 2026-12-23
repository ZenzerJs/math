import FourOnePin03G1080
import FourOnePin03Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin03Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : False :=
  FourOnePin03.noModel (FourOnePin03Prefix1150 h hs)
#print FourOnePin03Pins
#print axioms FourOnePin03Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
