import FourOnePin09G1080
import FourOnePin09Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin09Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : False :=
  FourOnePin09.noModel (FourOnePin09Prefix1149 h hs)
#print FourOnePin09Pins
#print axioms FourOnePin09Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
