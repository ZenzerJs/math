import FourOnePin16G1080
import FourOnePin16Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin16Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : False :=
  FourOnePin16.noModel (FourOnePin16Prefix1125 h hs)
#print FourOnePin16Pins
#print axioms FourOnePin16Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
