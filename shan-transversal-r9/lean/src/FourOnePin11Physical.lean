import FourOnePin11G1260
import FourOnePin11Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin11Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : False :=
  FourOnePin11.noModel (FourOnePin11Prefix1279 h hs)
#print FourOnePin11Pins
#print axioms FourOnePin11Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
