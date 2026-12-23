import FourPaschPin01G720
import FourPaschPin01Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
theorem FourPaschPin01Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : False :=
  FourPaschPin01.noModel (FourPaschPin01Prefix730 h hs)
#print FourPaschPin01Pins
#print axioms FourPaschPin01Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
