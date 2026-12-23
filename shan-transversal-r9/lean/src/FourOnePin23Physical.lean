import FourOnePin23G1080
import FourOnePin23Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin23Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : False :=
  FourOnePin23.noModel (FourOnePin23Prefix1195 h hs)
#print FourOnePin23Pins
#print axioms FourOnePin23Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
