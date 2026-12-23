import FourOnePin24G900
import FourOnePin24Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin24Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : False :=
  FourOnePin24.noModel (FourOnePin24Prefix1044 h hs)
#print FourOnePin24Pins
#print axioms FourOnePin24Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
