import FourOnePin06G720
import FourOnePin06Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin06Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : False :=
  FourOnePin06.noModel (FourOnePin06Prefix764 h hs)
#print FourOnePin06Pins
#print axioms FourOnePin06Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
