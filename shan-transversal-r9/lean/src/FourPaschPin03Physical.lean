import FourPaschPin03G540
import FourPaschPin03Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
theorem FourPaschPin03Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : False :=
  FourPaschPin03.noModel (FourPaschPin03Prefix656 h hs)
#print FourPaschPin03Pins
#print axioms FourPaschPin03Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
