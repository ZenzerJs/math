import FourOnePin13G1260
import FourOnePin13Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin13Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : False :=
  FourOnePin13.noModel (FourOnePin13Prefix1285 h hs)
#print FourOnePin13Pins
#print axioms FourOnePin13Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
