import FourOnePin02G900
import FourOnePin02Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin02Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : False :=
  FourOnePin02.noModel (FourOnePin02Prefix998 h hs)
#print FourOnePin02Pins
#print axioms FourOnePin02Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
