import FourOnePin18G1260
import FourOnePin18Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin18Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : False :=
  FourOnePin18.noModel (FourOnePin18Prefix1337 h hs)
#print FourOnePin18Pins
#print axioms FourOnePin18Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
