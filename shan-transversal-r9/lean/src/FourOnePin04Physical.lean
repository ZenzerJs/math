import FourOnePin04G1080
import FourOnePin04Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin04Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : False :=
  FourOnePin04.noModel (FourOnePin04Prefix1171 h hs)
#print FourOnePin04Pins
#print axioms FourOnePin04Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
