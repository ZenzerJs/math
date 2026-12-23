import FourOnePin17G1080
import FourOnePin17Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin17Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin17Pins,chosen rs p) : False :=
  FourOnePin17.noModel (FourOnePin17Prefix1132 h hs)
#print FourOnePin17Pins
#print axioms FourOnePin17Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
