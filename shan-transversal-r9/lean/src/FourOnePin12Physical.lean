import FourOnePin12G720
import FourOnePin12Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin12Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : False :=
  FourOnePin12.noModel (FourOnePin12Prefix839 h hs)
#print FourOnePin12Pins
#print axioms FourOnePin12Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
