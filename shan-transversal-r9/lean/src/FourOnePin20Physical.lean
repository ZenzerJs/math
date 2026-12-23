import FourOnePin20G1080
import FourOnePin20Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin20Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : False :=
  FourOnePin20.noModel (FourOnePin20Prefix1140 h hs)
#print FourOnePin20Pins
#print axioms FourOnePin20Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
