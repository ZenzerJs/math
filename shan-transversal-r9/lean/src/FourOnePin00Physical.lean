import FourOnePin00G900
import FourOnePin00Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin00Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : False :=
  FourOnePin00.noModel (FourOnePin00Prefix975 h hs)
#print FourOnePin00Pins
#print axioms FourOnePin00Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
