import FourOnePin10G1080
import FourOnePin10Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin10Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : False :=
  FourOnePin10.noModel (FourOnePin10Prefix1128 h hs)
#print FourOnePin10Pins
#print axioms FourOnePin10Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
